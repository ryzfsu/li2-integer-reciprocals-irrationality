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

def q11EdgeS005G011082P00U : Rat := ((497232431753810878599 : Rat) / 753885727751597005000)
def q11EdgeS005G011082P00LogArgument : Rat := ((970574745844730022278440379032196316202801 : Rat) / 568343690507555038615793327924970025000000)
def q11EdgeS005G011082P00AtanArgument : Rat := ((497232431753810878599 : Rat) / 850490831612500000000)
theorem q11EdgeS005G011082P00U_exact : q11EdgeS005G011082X - pinnedEdge 0 = q11EdgeS005G011082P00U := by
  have hBridge1 : q11EdgeS005G011082X = N3.frac (685703863691710129849) (753885727751597005000) := by simp only [q11EdgeS005G011082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (753885727751597005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (753885727751597005000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((685703863691710129849 : Int) * 32 - (8 : Int) * 753885727751597005000) * (753885727751597005000 : Int) = (497232431753810878599 : Int) * 753885727751597005000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G011082X - pinnedEdge 0) = N3.frac (497232431753810878599) (753885727751597005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G011082P00U = N3.frac (497232431753810878599) (753885727751597005000) := by simp only [q11EdgeS005G011082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (753885727751597005000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (753885727751597005000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (497232431753810878599 : Int) * 753885727751597005000 = (497232431753810878599 : Int) * 753885727751597005000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G011082X - pinnedEdge 0) = q11EdgeS005G011082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G011082P00LogArgument_exact : q11EdgeS005G011082P00U ^ 2 + q11EdgeS005G011082Y ^ 2 = q11EdgeS005G011082P00LogArgument := by
  have hBridge1 : q11EdgeS005G011082P00U = N3.frac (497232431753810878599) (753885727751597005000) := by simp only [q11EdgeS005G011082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (753885727751597005000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (753885727751597005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (568343690507555038615793327924970025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (497232431753810878599 : Int) * (497232431753810878599 : Int) * (568343690507555038615793327924970025000000 : Int) = (247240091187808192928284129032196316202801 : Int) * 753885727751597005000 * 753885727751597005000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G011082P00U * q11EdgeS005G011082P00U) = N3.frac (247240091187808192928284129032196316202801) (568343690507555038615793327924970025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082P00U ^ 2) = (q11EdgeS005G011082P00U * q11EdgeS005G011082P00U) := pow_two q11EdgeS005G011082P00U
  have hBridge8 : (q11EdgeS005G011082P00U ^ 2) = N3.frac (247240091187808192928284129032196316202801) (568343690507555038615793327924970025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((247240091187808192928284129032196316202801 : Int) * 22733747620302201544631733116998801 + (28933386186276873174006250000000000 : Int) * 568343690507555038615793327924970025000000) * (568343690507555038615793327924970025000000 : Int) = (970574745844730022278440379032196316202801 : Int) * 568343690507555038615793327924970025000000 * 22733747620302201544631733116998801 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G011082P00U ^ 2) + (q11EdgeS005G011082Y ^ 2)) = N3.frac (970574745844730022278440379032196316202801) (568343690507555038615793327924970025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G011082P00LogArgument = N3.frac (970574745844730022278440379032196316202801) (568343690507555038615793327924970025000000) := by simp only [q11EdgeS005G011082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (568343690507555038615793327924970025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (568343690507555038615793327924970025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (970574745844730022278440379032196316202801 : Int) * 568343690507555038615793327924970025000000 = (970574745844730022278440379032196316202801 : Int) * 568343690507555038615793327924970025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G011082P00U ^ 2) + (q11EdgeS005G011082Y ^ 2)) = q11EdgeS005G011082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G011082P00AtanArgument_exact : q11EdgeS005G011082P00U / q11EdgeS005G011082Y = q11EdgeS005G011082P00AtanArgument := by
  have hBridge1 : q11EdgeS005G011082P00U = N3.frac (497232431753810878599) (753885727751597005000) := by simp only [q11EdgeS005G011082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G011082Y = N3.frac (170098166322500000) (150777145550319401) := by simp only [q11EdgeS005G011082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (753885727751597005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (150777145550319401 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (850490831612500000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (170098166322500000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (497232431753810878599 : Int) * 150777145550319401 * (850490831612500000000 : Int) = (497232431753810878599 : Int) * 753885727751597005000 * (170098166322500000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G011082P00U / q11EdgeS005G011082Y) = N3.frac (497232431753810878599) (850490831612500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G011082P00AtanArgument = N3.frac (497232431753810878599) (850490831612500000000) := by simp only [q11EdgeS005G011082P00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (850490831612500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (850490831612500000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (497232431753810878599 : Int) * 850490831612500000000 = (497232431753810878599 : Int) * 850490831612500000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G011082P00U / q11EdgeS005G011082Y) = q11EdgeS005G011082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G011082P00LogK : Int := 1
def q11EdgeS005G011082P00LogDown : Rat := ((938831763689 : Rat) / 1099511627776)
def q11EdgeS005G011082P00LogUp : Rat := ((469415881845 : Rat) / 549755813888)
def q11EdgeS005G011082P00LogY : Rat := ((-160679864087 : Rat) / 2038343391465)
theorem q11EdgeS005G011082P00LogK_exact : logRed q11EdgeS005G011082P00LogArgument = q11EdgeS005G011082P00LogK := by
  have hBridge1 : q11EdgeS005G011082P00LogArgument = N3.frac (970574745844730022278440379032196316202801) (568343690507555038615793327924970025000000) := by simp only [q11EdgeS005G011082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (568343690507555038615793327924970025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-225634298808603375396422867439157465362799 : Int) * 970574745844730022278440379032196316202801 + (385321339671145647283629830852129429328461 : Int) * 568343690507555038615793327924970025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G011082P00LogArgument.num = (970574745844730022278440379032196316202801 : Int) ∧ q11EdgeS005G011082P00LogArgument.den = (568343690507555038615793327924970025000000 : Nat) := N3.canonical hInt2 (-225634298808603375396422867439157465362799) (385321339671145647283629830852129429328461) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 139 ≤ 970574745844730022278440379032196316202801 := by decide +kernel
  have hInt6 : (970574745844730022278440379032196316202801 : Nat) < 2 ^ (139 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 970574745844730022278440379032196316202801 = 139 := N3.log2 hInt5 hInt6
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
  have hInt21 : (970574745844730022278440379032196316202801 : Int) * 1 * (1136687381015110077231586655849940050000000 : Int) = (970574745844730022278440379032196316202801 : Int) * 568343690507555038615793327924970025000000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G011082P00LogArgument / pow2z (1 : Int)) = N3.frac (970574745844730022278440379032196316202801) (1136687381015110077231586655849940050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (970574745844730022278440379032196316202801 : Int) * 3 ≤ (4 : Int) * 1136687381015110077231586655849940050000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G011082P00LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (1136687381015110077231586655849940050000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 1136687381015110077231586655849940050000000 ≤ (970574745844730022278440379032196316202801 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G011082P00LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (139 : Int) - 138 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G011082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G011082P00LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 970574745844730022278440379032196316202801 : Int) - (Nat.log2 568343690507555038615793327924970025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G011082P00LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS005G011082P00LogDown_exact : rdn (q11EdgeS005G011082P00LogArgument / pow2z q11EdgeS005G011082P00LogK) = q11EdgeS005G011082P00LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G011082P00LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G011082P00LogK]
  have hBridge8 : pow2z q11EdgeS005G011082P00LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082P00LogArgument = N3.frac (970574745844730022278440379032196316202801) (568343690507555038615793327924970025000000) := by simp only [q11EdgeS005G011082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (568343690507555038615793327924970025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1136687381015110077231586655849940050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (970574745844730022278440379032196316202801 : Int) * 1 * (1136687381015110077231586655849940050000000 : Int) = (970574745844730022278440379032196316202801 : Int) * 568343690507555038615793327924970025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G011082P00LogArgument / pow2z q11EdgeS005G011082P00LogK) = N3.frac (970574745844730022278440379032196316202801) (1136687381015110077231586655849940050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1136687381015110077231586655849940050000000 : Nat) := by decide +kernel
  have hInt17 : (938831763689 : Int) * 1136687381015110077231586655849940050000000 ≤ (970574745844730022278440379032196316202801 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (970574745844730022278440379032196316202801 : Int) * 1099511627776 < ((938831763689 : Int)+1) * 1136687381015110077231586655849940050000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G011082P00LogArgument / pow2z q11EdgeS005G011082P00LogK)) = N3.frac (938831763689) 1099511627776 := root129_rdn_cert (938831763689 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G011082P00LogDown = N3.frac (938831763689) (1099511627776) := by simp only [q11EdgeS005G011082P00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (938831763689 : Int) * 1099511627776 = (938831763689 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G011082P00LogArgument / pow2z q11EdgeS005G011082P00LogK)) = q11EdgeS005G011082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G011082P00LogUp_exact : rup (q11EdgeS005G011082P00LogArgument / pow2z q11EdgeS005G011082P00LogK) = q11EdgeS005G011082P00LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G011082P00LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G011082P00LogK]
  have hBridge8 : pow2z q11EdgeS005G011082P00LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082P00LogArgument = N3.frac (970574745844730022278440379032196316202801) (568343690507555038615793327924970025000000) := by simp only [q11EdgeS005G011082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (568343690507555038615793327924970025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1136687381015110077231586655849940050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (970574745844730022278440379032196316202801 : Int) * 1 * (1136687381015110077231586655849940050000000 : Int) = (970574745844730022278440379032196316202801 : Int) * 568343690507555038615793327924970025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G011082P00LogArgument / pow2z q11EdgeS005G011082P00LogK) = N3.frac (970574745844730022278440379032196316202801) (1136687381015110077231586655849940050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1136687381015110077231586655849940050000000 : Nat) := by decide +kernel
  have hInt17 : ((938831763690 : Int)-1) * 1136687381015110077231586655849940050000000 < (970574745844730022278440379032196316202801 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (970574745844730022278440379032196316202801 : Int) * 1099511627776 ≤ (938831763690 : Int) * 1136687381015110077231586655849940050000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G011082P00LogArgument / pow2z q11EdgeS005G011082P00LogK)) = N3.frac (938831763690) 1099511627776 := root129_rup_cert (938831763690 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G011082P00LogUp = N3.frac (469415881845) (549755813888) := by simp only [q11EdgeS005G011082P00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (938831763690 : Int) * 549755813888 = (469415881845 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G011082P00LogArgument / pow2z q11EdgeS005G011082P00LogK)) = q11EdgeS005G011082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G011082P00LogY_exact : logCoordinate q11EdgeS005G011082P00LogDown = q11EdgeS005G011082P00LogY := by
  have hBridge1 : q11EdgeS005G011082P00LogDown = N3.frac (938831763689) (1099511627776) := by simp only [q11EdgeS005G011082P00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((938831763689 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-160679864087 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G011082P00LogDown - (1 : Rat)) = N3.frac (-160679864087) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((938831763689 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2038343391465 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G011082P00LogDown + (1 : Rat)) = N3.frac (2038343391465) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2038343391465 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2038343391465 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-160679864087 : Int) * 1099511627776 * (2038343391465 : Int) = (-160679864087 : Int) * 1099511627776 * (2038343391465 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G011082P00LogDown - (1 : Rat)) / (q11EdgeS005G011082P00LogDown + (1 : Rat))) = N3.frac (-160679864087) (2038343391465) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G011082P00LogDown = ((q11EdgeS005G011082P00LogDown - (1 : Rat)) / (q11EdgeS005G011082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G011082P00LogDown = N3.frac (-160679864087) (2038343391465) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G011082P00LogY = N3.frac (-160679864087) (2038343391465) := by simp only [q11EdgeS005G011082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2038343391465 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2038343391465 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-160679864087 : Int) * 2038343391465 = (-160679864087 : Int) * 2038343391465 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G011082P00LogDown = q11EdgeS005G011082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G011082P00LogH0 : Rat := ((31845271878072712601012979549361140571069499493738129202970225974602267825351198903975438774084113429766195470252590906595956 : Rat) / 31779200506766642556342409811693913217061138712203065064722981394649808278848912347420849613421291119524485836753929599609375)
def q11EdgeS005G011082P00LogH1 : Rat := ((2559118575863737515510594193627832456049847851911071685588734345247773121661985003042560888081849349 : Rat) / 7648711282009132617460471401358483377565153767595542312255161300977569388331828761165539249905859375)
def q11EdgeS005G011082P00LogH2 : Rat := ((369824990437697349283307147083425367145392189724577345262756161065978094496 : Rat) / 1840914288044376071334721423921414144645689829552623394906909866813056109375)
def q11EdgeS005G011082P00LogH3 : Rat := ((63604138119172242178374185594783251716672621884509 : Rat) / 443076655788703305630902469523121594240134516599375)
def q11EdgeS005G011082P00LogH4 : Rat := ((1701320139456539693125948 : Rat) / 15234427198939806861102825)
def q11EdgeS005G011082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G011082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G011082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G011082P00LogP1 : Rat := ((25818018723016792343569 : Rat) / 4154843781529038234846225)
def q11EdgeS005G011082P00LogP2 : Rat := ((666570090782045640810335263267576539335657761 : Rat) / 17262726848910518401203992319082659515849396750625)
def q11EdgeS005G011082P00LogP3 : Rat := ((17209519084013857340659000349246551168710423265844787611135313289009 : Rat) / 71723933300430236545508626906029122518663240112439872528840644161547640625)
def q11EdgeS005G011082P00LogP4 : Rat := ((444315685925184566969701083043332295623679878720348856866401438478699091066404490519533121 : Rat) / 298001738260096076004953431221759092632408588347878271906045245492632573571369951733722308437890625)
def q11EdgeS005G011082P00LogP5 : Rat := ((11471350698146463828905541532604422738522433106983082375323943798353222787523123304349937197994952886473306848849 : Rat) / 1238150669094804255441912070585477138327057352423496041482713560830512010864243338211201932990439913747707240393010244140625)
def q11EdgeS005G011082P00LogP6 : Rat := ((296167547103037155393049303319332514302442603593598467358511174228400310767596242440610794094766446380103034090105241021180433160202081 : Rat) / 5144322608084565404586751445050327499563007197986203333756226531167596484838440799594700151607621316613260857352604984754652635708765191504150390625)
theorem q11EdgeS005G011082P00LogH6_exact : hsum (q11EdgeS005G011082P00LogY ^ 2) 6 0 = q11EdgeS005G011082P00LogH6 := by
  have hBridge1 : q11EdgeS005G011082P00LogY = N3.frac (-160679864087) (2038343391465) := by simp only [q11EdgeS005G011082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2038343391465 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2038343391465 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4154843781529038234846225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-160679864087 : Int) * (-160679864087 : Int) * (4154843781529038234846225 : Int) = (25818018723016792343569 : Int) * 2038343391465 * 2038343391465 := by decide +kernel
  have hBridge6 : (q11EdgeS005G011082P00LogY * q11EdgeS005G011082P00LogY) = N3.frac (25818018723016792343569) (4154843781529038234846225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082P00LogY ^ 2) = (q11EdgeS005G011082P00LogY * q11EdgeS005G011082P00LogY) := pow_two q11EdgeS005G011082P00LogY
  have hBridge8 : (q11EdgeS005G011082P00LogY ^ 2) = N3.frac (25818018723016792343569) (4154843781529038234846225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082P00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G011082P00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G011082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G011082P00LogH5_exact : hsum (q11EdgeS005G011082P00LogY ^ 2) 5 1 = q11EdgeS005G011082P00LogH5 := by
  have hBridge1 : q11EdgeS005G011082P00LogY = N3.frac (-160679864087) (2038343391465) := by simp only [q11EdgeS005G011082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2038343391465 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2038343391465 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4154843781529038234846225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-160679864087 : Int) * (-160679864087 : Int) * (4154843781529038234846225 : Int) = (25818018723016792343569 : Int) * 2038343391465 * 2038343391465 := by decide +kernel
  have hBridge6 : (q11EdgeS005G011082P00LogY * q11EdgeS005G011082P00LogY) = N3.frac (25818018723016792343569) (4154843781529038234846225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082P00LogY ^ 2) = (q11EdgeS005G011082P00LogY * q11EdgeS005G011082P00LogY) := pow_two q11EdgeS005G011082P00LogY
  have hBridge8 : (q11EdgeS005G011082P00LogY ^ 2) = N3.frac (25818018723016792343569) (4154843781529038234846225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082P00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G011082P00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G011082P00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G011082P00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4154843781529038234846225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (25818018723016792343569 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4154843781529038234846225 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G011082P00LogY ^ 2) * q11EdgeS005G011082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G011082P00LogY ^ 2) * q11EdgeS005G011082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G011082P00LogY ^ 2) * q11EdgeS005G011082P00LogH6)) = q11EdgeS005G011082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G011082P00LogY ^ 2) 5 0 q11EdgeS005G011082P00LogH6 q11EdgeS005G011082P00LogH5 q11EdgeS005G011082P00LogH6_exact hBridge32
theorem q11EdgeS005G011082P00LogH4_exact : hsum (q11EdgeS005G011082P00LogY ^ 2) 4 2 = q11EdgeS005G011082P00LogH4 := by
  have hBridge1 : q11EdgeS005G011082P00LogY = N3.frac (-160679864087) (2038343391465) := by simp only [q11EdgeS005G011082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2038343391465 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2038343391465 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4154843781529038234846225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-160679864087 : Int) * (-160679864087 : Int) * (4154843781529038234846225 : Int) = (25818018723016792343569 : Int) * 2038343391465 * 2038343391465 := by decide +kernel
  have hBridge6 : (q11EdgeS005G011082P00LogY * q11EdgeS005G011082P00LogY) = N3.frac (25818018723016792343569) (4154843781529038234846225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082P00LogY ^ 2) = (q11EdgeS005G011082P00LogY * q11EdgeS005G011082P00LogY) := pow_two q11EdgeS005G011082P00LogY
  have hBridge8 : (q11EdgeS005G011082P00LogY ^ 2) = N3.frac (25818018723016792343569) (4154843781529038234846225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082P00LogH4 = N3.frac (1701320139456539693125948) (15234427198939806861102825) := by simp only [q11EdgeS005G011082P00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G011082P00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G011082P00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4154843781529038234846225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (45703281596819420583308475 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (25818018723016792343569 : Int) * (1 : Int) * (45703281596819420583308475 : Int) = (25818018723016792343569 : Int) * 4154843781529038234846225 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G011082P00LogY ^ 2) * q11EdgeS005G011082P00LogH5) = N3.frac (25818018723016792343569) (45703281596819420583308475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (45703281596819420583308475 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (15234427198939806861102825 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 45703281596819420583308475 + (25818018723016792343569 : Int) * 9) * (15234427198939806861102825 : Int) = (1701320139456539693125948 : Int) * 9 * 45703281596819420583308475 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G011082P00LogY ^ 2) * q11EdgeS005G011082P00LogH5)) = N3.frac (1701320139456539693125948) (15234427198939806861102825) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15234427198939806861102825 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (15234427198939806861102825 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1701320139456539693125948 : Int) * 15234427198939806861102825 = (1701320139456539693125948 : Int) * 15234427198939806861102825 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G011082P00LogY ^ 2) * q11EdgeS005G011082P00LogH5)) = q11EdgeS005G011082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G011082P00LogY ^ 2) 4 1 q11EdgeS005G011082P00LogH5 q11EdgeS005G011082P00LogH4 q11EdgeS005G011082P00LogH5_exact hBridge32
theorem q11EdgeS005G011082P00LogH3_exact : hsum (q11EdgeS005G011082P00LogY ^ 2) 3 3 = q11EdgeS005G011082P00LogH3 := by
  have hBridge1 : q11EdgeS005G011082P00LogY = N3.frac (-160679864087) (2038343391465) := by simp only [q11EdgeS005G011082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2038343391465 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2038343391465 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4154843781529038234846225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-160679864087 : Int) * (-160679864087 : Int) * (4154843781529038234846225 : Int) = (25818018723016792343569 : Int) * 2038343391465 * 2038343391465 := by decide +kernel
  have hBridge6 : (q11EdgeS005G011082P00LogY * q11EdgeS005G011082P00LogY) = N3.frac (25818018723016792343569) (4154843781529038234846225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082P00LogY ^ 2) = (q11EdgeS005G011082P00LogY * q11EdgeS005G011082P00LogY) := pow_two q11EdgeS005G011082P00LogY
  have hBridge8 : (q11EdgeS005G011082P00LogY ^ 2) = N3.frac (25818018723016792343569) (4154843781529038234846225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082P00LogH3 = N3.frac (63604138119172242178374185594783251716672621884509) (443076655788703305630902469523121594240134516599375) := by simp only [q11EdgeS005G011082P00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G011082P00LogH4 = N3.frac (1701320139456539693125948) (15234427198939806861102825) := by simp only [q11EdgeS005G011082P00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4154843781529038234846225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (15234427198939806861102825 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (63296665112671900804414638503303084891447788085625 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (25818018723016792343569 : Int) * (1701320139456539693125948 : Int) * (63296665112671900804414638503303084891447788085625 : Int) = (43924715214334481994221013068595260746404828412 : Int) * 4154843781529038234846225 * 15234427198939806861102825 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G011082P00LogY ^ 2) * q11EdgeS005G011082P00LogH4) = N3.frac (43924715214334481994221013068595260746404828412) (63296665112671900804414638503303084891447788085625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (63296665112671900804414638503303084891447788085625 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (443076655788703305630902469523121594240134516599375 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 63296665112671900804414638503303084891447788085625 + (43924715214334481994221013068595260746404828412 : Int) * 7) * (443076655788703305630902469523121594240134516599375 : Int) = (63604138119172242178374185594783251716672621884509 : Int) * 7 * 63296665112671900804414638503303084891447788085625 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G011082P00LogY ^ 2) * q11EdgeS005G011082P00LogH4)) = N3.frac (63604138119172242178374185594783251716672621884509) (443076655788703305630902469523121594240134516599375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (443076655788703305630902469523121594240134516599375 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (443076655788703305630902469523121594240134516599375 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (63604138119172242178374185594783251716672621884509 : Int) * 443076655788703305630902469523121594240134516599375 = (63604138119172242178374185594783251716672621884509 : Int) * 443076655788703305630902469523121594240134516599375 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G011082P00LogY ^ 2) * q11EdgeS005G011082P00LogH4)) = q11EdgeS005G011082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G011082P00LogY ^ 2) 3 2 q11EdgeS005G011082P00LogH4 q11EdgeS005G011082P00LogH3 q11EdgeS005G011082P00LogH4_exact hBridge32
theorem q11EdgeS005G011082P00LogH2_exact : hsum (q11EdgeS005G011082P00LogY ^ 2) 2 4 = q11EdgeS005G011082P00LogH2 := by
  have hBridge1 : q11EdgeS005G011082P00LogY = N3.frac (-160679864087) (2038343391465) := by simp only [q11EdgeS005G011082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2038343391465 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2038343391465 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4154843781529038234846225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-160679864087 : Int) * (-160679864087 : Int) * (4154843781529038234846225 : Int) = (25818018723016792343569 : Int) * 2038343391465 * 2038343391465 := by decide +kernel
  have hBridge6 : (q11EdgeS005G011082P00LogY * q11EdgeS005G011082P00LogY) = N3.frac (25818018723016792343569) (4154843781529038234846225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082P00LogY ^ 2) = (q11EdgeS005G011082P00LogY * q11EdgeS005G011082P00LogY) := pow_two q11EdgeS005G011082P00LogY
  have hBridge8 : (q11EdgeS005G011082P00LogY ^ 2) = N3.frac (25818018723016792343569) (4154843781529038234846225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082P00LogH2 = N3.frac (369824990437697349283307147083425367145392189724577345262756161065978094496) (1840914288044376071334721423921414144645689829552623394906909866813056109375) := by simp only [q11EdgeS005G011082P00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G011082P00LogH3 = N3.frac (63604138119172242178374185594783251716672621884509) (443076655788703305630902469523121594240134516599375) := by simp only [q11EdgeS005G011082P00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4154843781529038234846225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (443076655788703305630902469523121594240134516599375 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1840914288044376071334721423921414144645689829552623394906909866813056109375 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (25818018723016792343569 : Int) * (63604138119172242178374185594783251716672621884509 : Int) * (1840914288044376071334721423921414144645689829552623394906909866813056109375 : Int) = (1642132828822135016362862299142538216254223814052666281374187703366872621 : Int) * 4154843781529038234846225 * 443076655788703305630902469523121594240134516599375 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G011082P00LogY ^ 2) * q11EdgeS005G011082P00LogH3) = N3.frac (1642132828822135016362862299142538216254223814052666281374187703366872621) (1840914288044376071334721423921414144645689829552623394906909866813056109375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1840914288044376071334721423921414144645689829552623394906909866813056109375 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1840914288044376071334721423921414144645689829552623394906909866813056109375 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1840914288044376071334721423921414144645689829552623394906909866813056109375 + (1642132828822135016362862299142538216254223814052666281374187703366872621 : Int) * 5) * (1840914288044376071334721423921414144645689829552623394906909866813056109375 : Int) = (369824990437697349283307147083425367145392189724577345262756161065978094496 : Int) * 5 * 1840914288044376071334721423921414144645689829552623394906909866813056109375 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G011082P00LogY ^ 2) * q11EdgeS005G011082P00LogH3)) = N3.frac (369824990437697349283307147083425367145392189724577345262756161065978094496) (1840914288044376071334721423921414144645689829552623394906909866813056109375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1840914288044376071334721423921414144645689829552623394906909866813056109375 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1840914288044376071334721423921414144645689829552623394906909866813056109375 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (369824990437697349283307147083425367145392189724577345262756161065978094496 : Int) * 1840914288044376071334721423921414144645689829552623394906909866813056109375 = (369824990437697349283307147083425367145392189724577345262756161065978094496 : Int) * 1840914288044376071334721423921414144645689829552623394906909866813056109375 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G011082P00LogY ^ 2) * q11EdgeS005G011082P00LogH3)) = q11EdgeS005G011082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G011082P00LogY ^ 2) 2 3 q11EdgeS005G011082P00LogH3 q11EdgeS005G011082P00LogH2 q11EdgeS005G011082P00LogH3_exact hBridge32
theorem q11EdgeS005G011082P00LogH1_exact : hsum (q11EdgeS005G011082P00LogY ^ 2) 1 5 = q11EdgeS005G011082P00LogH1 := by
  have hBridge1 : q11EdgeS005G011082P00LogY = N3.frac (-160679864087) (2038343391465) := by simp only [q11EdgeS005G011082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2038343391465 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2038343391465 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4154843781529038234846225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-160679864087 : Int) * (-160679864087 : Int) * (4154843781529038234846225 : Int) = (25818018723016792343569 : Int) * 2038343391465 * 2038343391465 := by decide +kernel
  have hBridge6 : (q11EdgeS005G011082P00LogY * q11EdgeS005G011082P00LogY) = N3.frac (25818018723016792343569) (4154843781529038234846225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082P00LogY ^ 2) = (q11EdgeS005G011082P00LogY * q11EdgeS005G011082P00LogY) := pow_two q11EdgeS005G011082P00LogY
  have hBridge8 : (q11EdgeS005G011082P00LogY ^ 2) = N3.frac (25818018723016792343569) (4154843781529038234846225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082P00LogH1 = N3.frac (2559118575863737515510594193627832456049847851911071685588734345247773121661985003042560888081849349) (7648711282009132617460471401358483377565153767595542312255161300977569388331828761165539249905859375) := by simp only [q11EdgeS005G011082P00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G011082P00LogH2 = N3.frac (369824990437697349283307147083425367145392189724577345262756161065978094496) (1840914288044376071334721423921414144645689829552623394906909866813056109375) := by simp only [q11EdgeS005G011082P00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4154843781529038234846225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1840914288044376071334721423921414144645689829552623394906909866813056109375 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (7648711282009132617460471401358483377565153767595542312255161300977569388331828761165539249905859375 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (25818018723016792343569 : Int) * (369824990437697349283307147083425367145392189724577345262756161065978094496 : Int) * (7648711282009132617460471401358483377565153767595542312255161300977569388331828761165539249905859375 : Int) = (9548148527359976357103726508337996861463262712557581503680578255249992218042082654047804779896224 : Int) * 4154843781529038234846225 * 1840914288044376071334721423921414144645689829552623394906909866813056109375 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G011082P00LogY ^ 2) * q11EdgeS005G011082P00LogH2) = N3.frac (9548148527359976357103726508337996861463262712557581503680578255249992218042082654047804779896224) (7648711282009132617460471401358483377565153767595542312255161300977569388331828761165539249905859375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (7648711282009132617460471401358483377565153767595542312255161300977569388331828761165539249905859375 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (7648711282009132617460471401358483377565153767595542312255161300977569388331828761165539249905859375 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 7648711282009132617460471401358483377565153767595542312255161300977569388331828761165539249905859375 + (9548148527359976357103726508337996861463262712557581503680578255249992218042082654047804779896224 : Int) * 3) * (7648711282009132617460471401358483377565153767595542312255161300977569388331828761165539249905859375 : Int) = (2559118575863737515510594193627832456049847851911071685588734345247773121661985003042560888081849349 : Int) * 3 * 7648711282009132617460471401358483377565153767595542312255161300977569388331828761165539249905859375 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G011082P00LogY ^ 2) * q11EdgeS005G011082P00LogH2)) = N3.frac (2559118575863737515510594193627832456049847851911071685588734345247773121661985003042560888081849349) (7648711282009132617460471401358483377565153767595542312255161300977569388331828761165539249905859375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7648711282009132617460471401358483377565153767595542312255161300977569388331828761165539249905859375 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (7648711282009132617460471401358483377565153767595542312255161300977569388331828761165539249905859375 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2559118575863737515510594193627832456049847851911071685588734345247773121661985003042560888081849349 : Int) * 7648711282009132617460471401358483377565153767595542312255161300977569388331828761165539249905859375 = (2559118575863737515510594193627832456049847851911071685588734345247773121661985003042560888081849349 : Int) * 7648711282009132617460471401358483377565153767595542312255161300977569388331828761165539249905859375 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G011082P00LogY ^ 2) * q11EdgeS005G011082P00LogH2)) = q11EdgeS005G011082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G011082P00LogY ^ 2) 1 4 q11EdgeS005G011082P00LogH2 q11EdgeS005G011082P00LogH1 q11EdgeS005G011082P00LogH2_exact hBridge32
theorem q11EdgeS005G011082P00LogH0_exact : hsum (q11EdgeS005G011082P00LogY ^ 2) 0 6 = q11EdgeS005G011082P00LogH0 := by
  have hBridge1 : q11EdgeS005G011082P00LogY = N3.frac (-160679864087) (2038343391465) := by simp only [q11EdgeS005G011082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2038343391465 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2038343391465 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4154843781529038234846225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-160679864087 : Int) * (-160679864087 : Int) * (4154843781529038234846225 : Int) = (25818018723016792343569 : Int) * 2038343391465 * 2038343391465 := by decide +kernel
  have hBridge6 : (q11EdgeS005G011082P00LogY * q11EdgeS005G011082P00LogY) = N3.frac (25818018723016792343569) (4154843781529038234846225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082P00LogY ^ 2) = (q11EdgeS005G011082P00LogY * q11EdgeS005G011082P00LogY) := pow_two q11EdgeS005G011082P00LogY
  have hBridge8 : (q11EdgeS005G011082P00LogY ^ 2) = N3.frac (25818018723016792343569) (4154843781529038234846225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082P00LogH0 = N3.frac (31845271878072712601012979549361140571069499493738129202970225974602267825351198903975438774084113429766195470252590906595956) (31779200506766642556342409811693913217061138712203065064722981394649808278848912347420849613421291119524485836753929599609375) := by simp only [q11EdgeS005G011082P00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G011082P00LogH1 = N3.frac (2559118575863737515510594193627832456049847851911071685588734345247773121661985003042560888081849349) (7648711282009132617460471401358483377565153767595542312255161300977569388331828761165539249905859375) := by simp only [q11EdgeS005G011082P00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4154843781529038234846225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (7648711282009132617460471401358483377565153767595542312255161300977569388331828761165539249905859375 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (31779200506766642556342409811693913217061138712203065064722981394649808278848912347420849613421291119524485836753929599609375 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (25818018723016792343569 : Int) * (2559118575863737515510594193627832456049847851911071685588734345247773121661985003042560888081849349 : Int) * (31779200506766642556342409811693913217061138712203065064722981394649808278848912347420849613421291119524485836753929599609375 : Int) = (66071371306070044670569737667227354008360781535064138247244579952459546502286556554589160662822310241709633498661306986581 : Int) * 4154843781529038234846225 * 7648711282009132617460471401358483377565153767595542312255161300977569388331828761165539249905859375 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G011082P00LogY ^ 2) * q11EdgeS005G011082P00LogH1) = N3.frac (66071371306070044670569737667227354008360781535064138247244579952459546502286556554589160662822310241709633498661306986581) (31779200506766642556342409811693913217061138712203065064722981394649808278848912347420849613421291119524485836753929599609375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (31779200506766642556342409811693913217061138712203065064722981394649808278848912347420849613421291119524485836753929599609375 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (31779200506766642556342409811693913217061138712203065064722981394649808278848912347420849613421291119524485836753929599609375 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 31779200506766642556342409811693913217061138712203065064722981394649808278848912347420849613421291119524485836753929599609375 + (66071371306070044670569737667227354008360781535064138247244579952459546502286556554589160662822310241709633498661306986581 : Int) * 1) * (31779200506766642556342409811693913217061138712203065064722981394649808278848912347420849613421291119524485836753929599609375 : Int) = (31845271878072712601012979549361140571069499493738129202970225974602267825351198903975438774084113429766195470252590906595956 : Int) * 1 * 31779200506766642556342409811693913217061138712203065064722981394649808278848912347420849613421291119524485836753929599609375 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G011082P00LogY ^ 2) * q11EdgeS005G011082P00LogH1)) = N3.frac (31845271878072712601012979549361140571069499493738129202970225974602267825351198903975438774084113429766195470252590906595956) (31779200506766642556342409811693913217061138712203065064722981394649808278848912347420849613421291119524485836753929599609375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (31779200506766642556342409811693913217061138712203065064722981394649808278848912347420849613421291119524485836753929599609375 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (31779200506766642556342409811693913217061138712203065064722981394649808278848912347420849613421291119524485836753929599609375 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (31845271878072712601012979549361140571069499493738129202970225974602267825351198903975438774084113429766195470252590906595956 : Int) * 31779200506766642556342409811693913217061138712203065064722981394649808278848912347420849613421291119524485836753929599609375 = (31845271878072712601012979549361140571069499493738129202970225974602267825351198903975438774084113429766195470252590906595956 : Int) * 31779200506766642556342409811693913217061138712203065064722981394649808278848912347420849613421291119524485836753929599609375 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G011082P00LogY ^ 2) * q11EdgeS005G011082P00LogH1)) = q11EdgeS005G011082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G011082P00LogY ^ 2) 0 5 q11EdgeS005G011082P00LogH1 q11EdgeS005G011082P00LogH0 q11EdgeS005G011082P00LogH1_exact hBridge32
theorem q11EdgeS005G011082P00LogP0_exact : (q11EdgeS005G011082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G011082P00LogP0 := by
  have hBridge1 : q11EdgeS005G011082P00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G011082P00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G011082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G011082P00LogP1_exact : (q11EdgeS005G011082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G011082P00LogP1 := by
  have hBridge1 : q11EdgeS005G011082P00LogP1 = N3.frac (25818018723016792343569) (4154843781529038234846225) := by simp only [q11EdgeS005G011082P00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G011082P00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G011082P00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G011082P00LogY = N3.frac (-160679864087) (2038343391465) := by simp only [q11EdgeS005G011082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2038343391465 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2038343391465 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4154843781529038234846225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-160679864087 : Int) * (-160679864087 : Int) * (4154843781529038234846225 : Int) = (25818018723016792343569 : Int) * 2038343391465 * 2038343391465 := by decide +kernel
  have hBridge8 : (q11EdgeS005G011082P00LogY * q11EdgeS005G011082P00LogY) = N3.frac (25818018723016792343569) (4154843781529038234846225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082P00LogY ^ 2) = (q11EdgeS005G011082P00LogY * q11EdgeS005G011082P00LogY) := pow_two q11EdgeS005G011082P00LogY
  have hBridge10 : (q11EdgeS005G011082P00LogY ^ 2) = N3.frac (25818018723016792343569) (4154843781529038234846225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4154843781529038234846225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4154843781529038234846225 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (25818018723016792343569 : Int) * (4154843781529038234846225 : Int) = (25818018723016792343569 : Int) * 1 * 4154843781529038234846225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G011082P00LogP0 * (q11EdgeS005G011082P00LogY ^ 2)) = N3.frac (25818018723016792343569) (4154843781529038234846225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4154843781529038234846225 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4154843781529038234846225 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (25818018723016792343569 : Int) * 4154843781529038234846225 = (25818018723016792343569 : Int) * 4154843781529038234846225 := by decide +kernel
  have hBridge19 : (q11EdgeS005G011082P00LogP0 * (q11EdgeS005G011082P00LogY ^ 2)) = q11EdgeS005G011082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082P00LogY ^ 2) 0 q11EdgeS005G011082P00LogP0 q11EdgeS005G011082P00LogP1 q11EdgeS005G011082P00LogP0_exact hBridge19
theorem q11EdgeS005G011082P00LogP2_exact : (q11EdgeS005G011082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G011082P00LogP2 := by
  have hBridge1 : q11EdgeS005G011082P00LogP2 = N3.frac (666570090782045640810335263267576539335657761) (17262726848910518401203992319082659515849396750625) := by simp only [q11EdgeS005G011082P00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G011082P00LogP1 = N3.frac (25818018723016792343569) (4154843781529038234846225) := by simp only [q11EdgeS005G011082P00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G011082P00LogY = N3.frac (-160679864087) (2038343391465) := by simp only [q11EdgeS005G011082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2038343391465 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2038343391465 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4154843781529038234846225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-160679864087 : Int) * (-160679864087 : Int) * (4154843781529038234846225 : Int) = (25818018723016792343569 : Int) * 2038343391465 * 2038343391465 := by decide +kernel
  have hBridge8 : (q11EdgeS005G011082P00LogY * q11EdgeS005G011082P00LogY) = N3.frac (25818018723016792343569) (4154843781529038234846225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082P00LogY ^ 2) = (q11EdgeS005G011082P00LogY * q11EdgeS005G011082P00LogY) := pow_two q11EdgeS005G011082P00LogY
  have hBridge10 : (q11EdgeS005G011082P00LogY ^ 2) = N3.frac (25818018723016792343569) (4154843781529038234846225) := hBridge9.trans hBridge8
  have hInt11 : (4154843781529038234846225 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4154843781529038234846225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (17262726848910518401203992319082659515849396750625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (25818018723016792343569 : Int) * (25818018723016792343569 : Int) * (17262726848910518401203992319082659515849396750625 : Int) = (666570090782045640810335263267576539335657761 : Int) * 4154843781529038234846225 * 4154843781529038234846225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G011082P00LogP1 * (q11EdgeS005G011082P00LogY ^ 2)) = N3.frac (666570090782045640810335263267576539335657761) (17262726848910518401203992319082659515849396750625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17262726848910518401203992319082659515849396750625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (17262726848910518401203992319082659515849396750625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (666570090782045640810335263267576539335657761 : Int) * 17262726848910518401203992319082659515849396750625 = (666570090782045640810335263267576539335657761 : Int) * 17262726848910518401203992319082659515849396750625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G011082P00LogP1 * (q11EdgeS005G011082P00LogY ^ 2)) = q11EdgeS005G011082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082P00LogY ^ 2) 1 q11EdgeS005G011082P00LogP1 q11EdgeS005G011082P00LogP2 q11EdgeS005G011082P00LogP1_exact hBridge19
theorem q11EdgeS005G011082P00LogP3_exact : (q11EdgeS005G011082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G011082P00LogP3 := by
  have hBridge1 : q11EdgeS005G011082P00LogP3 = N3.frac (17209519084013857340659000349246551168710423265844787611135313289009) (71723933300430236545508626906029122518663240112439872528840644161547640625) := by simp only [q11EdgeS005G011082P00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G011082P00LogP2 = N3.frac (666570090782045640810335263267576539335657761) (17262726848910518401203992319082659515849396750625) := by simp only [q11EdgeS005G011082P00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G011082P00LogY = N3.frac (-160679864087) (2038343391465) := by simp only [q11EdgeS005G011082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2038343391465 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2038343391465 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4154843781529038234846225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-160679864087 : Int) * (-160679864087 : Int) * (4154843781529038234846225 : Int) = (25818018723016792343569 : Int) * 2038343391465 * 2038343391465 := by decide +kernel
  have hBridge8 : (q11EdgeS005G011082P00LogY * q11EdgeS005G011082P00LogY) = N3.frac (25818018723016792343569) (4154843781529038234846225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082P00LogY ^ 2) = (q11EdgeS005G011082P00LogY * q11EdgeS005G011082P00LogY) := pow_two q11EdgeS005G011082P00LogY
  have hBridge10 : (q11EdgeS005G011082P00LogY ^ 2) = N3.frac (25818018723016792343569) (4154843781529038234846225) := hBridge9.trans hBridge8
  have hInt11 : (17262726848910518401203992319082659515849396750625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4154843781529038234846225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (71723933300430236545508626906029122518663240112439872528840644161547640625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (666570090782045640810335263267576539335657761 : Int) * (25818018723016792343569 : Int) * (71723933300430236545508626906029122518663240112439872528840644161547640625 : Int) = (17209519084013857340659000349246551168710423265844787611135313289009 : Int) * 17262726848910518401203992319082659515849396750625 * 4154843781529038234846225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G011082P00LogP2 * (q11EdgeS005G011082P00LogY ^ 2)) = N3.frac (17209519084013857340659000349246551168710423265844787611135313289009) (71723933300430236545508626906029122518663240112439872528840644161547640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (71723933300430236545508626906029122518663240112439872528840644161547640625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (71723933300430236545508626906029122518663240112439872528840644161547640625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (17209519084013857340659000349246551168710423265844787611135313289009 : Int) * 71723933300430236545508626906029122518663240112439872528840644161547640625 = (17209519084013857340659000349246551168710423265844787611135313289009 : Int) * 71723933300430236545508626906029122518663240112439872528840644161547640625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G011082P00LogP2 * (q11EdgeS005G011082P00LogY ^ 2)) = q11EdgeS005G011082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082P00LogY ^ 2) 2 q11EdgeS005G011082P00LogP2 q11EdgeS005G011082P00LogP3 q11EdgeS005G011082P00LogP2_exact hBridge19
theorem q11EdgeS005G011082P00LogP4_exact : (q11EdgeS005G011082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G011082P00LogP4 := by
  have hBridge1 : q11EdgeS005G011082P00LogP4 = N3.frac (444315685925184566969701083043332295623679878720348856866401438478699091066404490519533121) (298001738260096076004953431221759092632408588347878271906045245492632573571369951733722308437890625) := by simp only [q11EdgeS005G011082P00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G011082P00LogP3 = N3.frac (17209519084013857340659000349246551168710423265844787611135313289009) (71723933300430236545508626906029122518663240112439872528840644161547640625) := by simp only [q11EdgeS005G011082P00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G011082P00LogY = N3.frac (-160679864087) (2038343391465) := by simp only [q11EdgeS005G011082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2038343391465 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2038343391465 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4154843781529038234846225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-160679864087 : Int) * (-160679864087 : Int) * (4154843781529038234846225 : Int) = (25818018723016792343569 : Int) * 2038343391465 * 2038343391465 := by decide +kernel
  have hBridge8 : (q11EdgeS005G011082P00LogY * q11EdgeS005G011082P00LogY) = N3.frac (25818018723016792343569) (4154843781529038234846225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082P00LogY ^ 2) = (q11EdgeS005G011082P00LogY * q11EdgeS005G011082P00LogY) := pow_two q11EdgeS005G011082P00LogY
  have hBridge10 : (q11EdgeS005G011082P00LogY ^ 2) = N3.frac (25818018723016792343569) (4154843781529038234846225) := hBridge9.trans hBridge8
  have hInt11 : (71723933300430236545508626906029122518663240112439872528840644161547640625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4154843781529038234846225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (298001738260096076004953431221759092632408588347878271906045245492632573571369951733722308437890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (17209519084013857340659000349246551168710423265844787611135313289009 : Int) * (25818018723016792343569 : Int) * (298001738260096076004953431221759092632408588347878271906045245492632573571369951733722308437890625 : Int) = (444315685925184566969701083043332295623679878720348856866401438478699091066404490519533121 : Int) * 71723933300430236545508626906029122518663240112439872528840644161547640625 * 4154843781529038234846225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G011082P00LogP3 * (q11EdgeS005G011082P00LogY ^ 2)) = N3.frac (444315685925184566969701083043332295623679878720348856866401438478699091066404490519533121) (298001738260096076004953431221759092632408588347878271906045245492632573571369951733722308437890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (298001738260096076004953431221759092632408588347878271906045245492632573571369951733722308437890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (298001738260096076004953431221759092632408588347878271906045245492632573571369951733722308437890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (444315685925184566969701083043332295623679878720348856866401438478699091066404490519533121 : Int) * 298001738260096076004953431221759092632408588347878271906045245492632573571369951733722308437890625 = (444315685925184566969701083043332295623679878720348856866401438478699091066404490519533121 : Int) * 298001738260096076004953431221759092632408588347878271906045245492632573571369951733722308437890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G011082P00LogP3 * (q11EdgeS005G011082P00LogY ^ 2)) = q11EdgeS005G011082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082P00LogY ^ 2) 3 q11EdgeS005G011082P00LogP3 q11EdgeS005G011082P00LogP4 q11EdgeS005G011082P00LogP3_exact hBridge19
theorem q11EdgeS005G011082P00LogP5_exact : (q11EdgeS005G011082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G011082P00LogP5 := by
  have hBridge1 : q11EdgeS005G011082P00LogP5 = N3.frac (11471350698146463828905541532604422738522433106983082375323943798353222787523123304349937197994952886473306848849) (1238150669094804255441912070585477138327057352423496041482713560830512010864243338211201932990439913747707240393010244140625) := by simp only [q11EdgeS005G011082P00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G011082P00LogP4 = N3.frac (444315685925184566969701083043332295623679878720348856866401438478699091066404490519533121) (298001738260096076004953431221759092632408588347878271906045245492632573571369951733722308437890625) := by simp only [q11EdgeS005G011082P00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G011082P00LogY = N3.frac (-160679864087) (2038343391465) := by simp only [q11EdgeS005G011082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2038343391465 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2038343391465 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4154843781529038234846225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-160679864087 : Int) * (-160679864087 : Int) * (4154843781529038234846225 : Int) = (25818018723016792343569 : Int) * 2038343391465 * 2038343391465 := by decide +kernel
  have hBridge8 : (q11EdgeS005G011082P00LogY * q11EdgeS005G011082P00LogY) = N3.frac (25818018723016792343569) (4154843781529038234846225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082P00LogY ^ 2) = (q11EdgeS005G011082P00LogY * q11EdgeS005G011082P00LogY) := pow_two q11EdgeS005G011082P00LogY
  have hBridge10 : (q11EdgeS005G011082P00LogY ^ 2) = N3.frac (25818018723016792343569) (4154843781529038234846225) := hBridge9.trans hBridge8
  have hInt11 : (298001738260096076004953431221759092632408588347878271906045245492632573571369951733722308437890625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4154843781529038234846225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1238150669094804255441912070585477138327057352423496041482713560830512010864243338211201932990439913747707240393010244140625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (444315685925184566969701083043332295623679878720348856866401438478699091066404490519533121 : Int) * (25818018723016792343569 : Int) * (1238150669094804255441912070585477138327057352423496041482713560830512010864243338211201932990439913747707240393010244140625 : Int) = (11471350698146463828905541532604422738522433106983082375323943798353222787523123304349937197994952886473306848849 : Int) * 298001738260096076004953431221759092632408588347878271906045245492632573571369951733722308437890625 * 4154843781529038234846225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G011082P00LogP4 * (q11EdgeS005G011082P00LogY ^ 2)) = N3.frac (11471350698146463828905541532604422738522433106983082375323943798353222787523123304349937197994952886473306848849) (1238150669094804255441912070585477138327057352423496041482713560830512010864243338211201932990439913747707240393010244140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1238150669094804255441912070585477138327057352423496041482713560830512010864243338211201932990439913747707240393010244140625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1238150669094804255441912070585477138327057352423496041482713560830512010864243338211201932990439913747707240393010244140625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (11471350698146463828905541532604422738522433106983082375323943798353222787523123304349937197994952886473306848849 : Int) * 1238150669094804255441912070585477138327057352423496041482713560830512010864243338211201932990439913747707240393010244140625 = (11471350698146463828905541532604422738522433106983082375323943798353222787523123304349937197994952886473306848849 : Int) * 1238150669094804255441912070585477138327057352423496041482713560830512010864243338211201932990439913747707240393010244140625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G011082P00LogP4 * (q11EdgeS005G011082P00LogY ^ 2)) = q11EdgeS005G011082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082P00LogY ^ 2) 4 q11EdgeS005G011082P00LogP4 q11EdgeS005G011082P00LogP5 q11EdgeS005G011082P00LogP4_exact hBridge19
theorem q11EdgeS005G011082P00LogP6_exact : (q11EdgeS005G011082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G011082P00LogP6 := by
  have hBridge1 : q11EdgeS005G011082P00LogP6 = N3.frac (296167547103037155393049303319332514302442603593598467358511174228400310767596242440610794094766446380103034090105241021180433160202081) (5144322608084565404586751445050327499563007197986203333756226531167596484838440799594700151607621316613260857352604984754652635708765191504150390625) := by simp only [q11EdgeS005G011082P00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G011082P00LogP5 = N3.frac (11471350698146463828905541532604422738522433106983082375323943798353222787523123304349937197994952886473306848849) (1238150669094804255441912070585477138327057352423496041482713560830512010864243338211201932990439913747707240393010244140625) := by simp only [q11EdgeS005G011082P00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G011082P00LogY = N3.frac (-160679864087) (2038343391465) := by simp only [q11EdgeS005G011082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2038343391465 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2038343391465 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4154843781529038234846225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-160679864087 : Int) * (-160679864087 : Int) * (4154843781529038234846225 : Int) = (25818018723016792343569 : Int) * 2038343391465 * 2038343391465 := by decide +kernel
  have hBridge8 : (q11EdgeS005G011082P00LogY * q11EdgeS005G011082P00LogY) = N3.frac (25818018723016792343569) (4154843781529038234846225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082P00LogY ^ 2) = (q11EdgeS005G011082P00LogY * q11EdgeS005G011082P00LogY) := pow_two q11EdgeS005G011082P00LogY
  have hBridge10 : (q11EdgeS005G011082P00LogY ^ 2) = N3.frac (25818018723016792343569) (4154843781529038234846225) := hBridge9.trans hBridge8
  have hInt11 : (1238150669094804255441912070585477138327057352423496041482713560830512010864243338211201932990439913747707240393010244140625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4154843781529038234846225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5144322608084565404586751445050327499563007197986203333756226531167596484838440799594700151607621316613260857352604984754652635708765191504150390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11471350698146463828905541532604422738522433106983082375323943798353222787523123304349937197994952886473306848849 : Int) * (25818018723016792343569 : Int) * (5144322608084565404586751445050327499563007197986203333756226531167596484838440799594700151607621316613260857352604984754652635708765191504150390625 : Int) = (296167547103037155393049303319332514302442603593598467358511174228400310767596242440610794094766446380103034090105241021180433160202081 : Int) * 1238150669094804255441912070585477138327057352423496041482713560830512010864243338211201932990439913747707240393010244140625 * 4154843781529038234846225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G011082P00LogP5 * (q11EdgeS005G011082P00LogY ^ 2)) = N3.frac (296167547103037155393049303319332514302442603593598467358511174228400310767596242440610794094766446380103034090105241021180433160202081) (5144322608084565404586751445050327499563007197986203333756226531167596484838440799594700151607621316613260857352604984754652635708765191504150390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5144322608084565404586751445050327499563007197986203333756226531167596484838440799594700151607621316613260857352604984754652635708765191504150390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5144322608084565404586751445050327499563007197986203333756226531167596484838440799594700151607621316613260857352604984754652635708765191504150390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (296167547103037155393049303319332514302442603593598467358511174228400310767596242440610794094766446380103034090105241021180433160202081 : Int) * 5144322608084565404586751445050327499563007197986203333756226531167596484838440799594700151607621316613260857352604984754652635708765191504150390625 = (296167547103037155393049303319332514302442603593598467358511174228400310767596242440610794094766446380103034090105241021180433160202081 : Int) * 5144322608084565404586751445050327499563007197986203333756226531167596484838440799594700151607621316613260857352604984754652635708765191504150390625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G011082P00LogP5 * (q11EdgeS005G011082P00LogY ^ 2)) = q11EdgeS005G011082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082P00LogY ^ 2) 5 q11EdgeS005G011082P00LogP5 q11EdgeS005G011082P00LogP6 q11EdgeS005G011082P00LogP5_exact hBridge19
def q11EdgeS005G011082P00LogPositive : QI := ⟨((588416943849 : Rat) / 1099511627776), ((588416943851 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G011082P00LogPositive_exact : logPos q11EdgeS005G011082P00LogArgument q11EdgeS005G011082P00LogK = q11EdgeS005G011082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G011082P00LogArgument q11EdgeS005G011082P00LogK q11EdgeS005G011082P00LogDown q11EdgeS005G011082P00LogUp q11EdgeS005G011082P00LogY q11EdgeS005G011082P00LogH0 q11EdgeS005G011082P00LogP6 q11EdgeS005G011082P00LogPositive
    q11EdgeS005G011082P00LogDown_exact q11EdgeS005G011082P00LogUp_exact q11EdgeS005G011082P00LogY_exact q11EdgeS005G011082P00LogH0_exact q11EdgeS005G011082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G011082P00LogDown = N3.frac (938831763689) (1099511627776) := by simp only [q11EdgeS005G011082P00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G011082P00LogUp = N3.frac (469415881845) (549755813888) := by simp only [q11EdgeS005G011082P00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G011082P00LogY = N3.frac (-160679864087) (2038343391465) := by simp only [q11EdgeS005G011082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G011082P00LogH0 = N3.frac (31845271878072712601012979549361140571069499493738129202970225974602267825351198903975438774084113429766195470252590906595956) (31779200506766642556342409811693913217061138712203065064722981394649808278848912347420849613421291119524485836753929599609375) := by simp only [q11EdgeS005G011082P00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G011082P00LogP6 = N3.frac (296167547103037155393049303319332514302442603593598467358511174228400310767596242440610794094766446380103034090105241021180433160202081) (5144322608084565404586751445050327499563007197986203333756226531167596484838440799594700151607621316613260857352604984754652635708765191504150390625) := by simp only [q11EdgeS005G011082P00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (938831763689 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G011082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2038343391465 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-160679864087 : Int) * 1 < (0 : Int) * 2038343391465 := by decide +kernel
  have hBridge16 : q11EdgeS005G011082P00LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G011082P00LogY) = N3.frac (160679864087) (2038343391465) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-160679864087) (2038343391465))
  have hInt18 : (2038343391465 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (31779200506766642556342409811693913217061138712203065064722981394649808278848912347420849613421291119524485836753929599609375 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (64776923339008964869626384961379063083361790182886798225795501626696585813120926420568328946672888722410627138599363206733622976708984375 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-160679864087 : Int) * (31845271878072712601012979549361140571069499493738129202970225974602267825351198903975438774084113429766195470252590906595956 : Int) * (64776923339008964869626384961379063083361790182886798225795501626696585813120926420568328946672888722410627138599363206733622976708984375 : Int) = (-5116893957182286696234177812514258574638748742884957907902901546306769508059403692933276866206025243800723708347261358431450321903832172 : Int) * 2038343391465 * 31779200506766642556342409811693913217061138712203065064722981394649808278848912347420849613421291119524485836753929599609375 := by decide +kernel
  have hBridge22 : (q11EdgeS005G011082P00LogY * q11EdgeS005G011082P00LogH0) = N3.frac (-5116893957182286696234177812514258574638748742884957907902901546306769508059403692933276866206025243800723708347261358431450321903832172) (64776923339008964869626384961379063083361790182886798225795501626696585813120926420568328946672888722410627138599363206733622976708984375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (64776923339008964869626384961379063083361790182886798225795501626696585813120926420568328946672888722410627138599363206733622976708984375 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (64776923339008964869626384961379063083361790182886798225795501626696585813120926420568328946672888722410627138599363206733622976708984375 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-5116893957182286696234177812514258574638748742884957907902901546306769508059403692933276866206025243800723708347261358431450321903832172 : Int) * (64776923339008964869626384961379063083361790182886798225795501626696585813120926420568328946672888722410627138599363206733622976708984375 : Int) = (-10233787914364573392468355625028517149277497485769915815805803092613539016118807385866553732412050487601447416694522716862900643807664344 : Int) * 1 * 64776923339008964869626384961379063083361790182886798225795501626696585813120926420568328946672888722410627138599363206733622976708984375 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G011082P00LogY * q11EdgeS005G011082P00LogH0)) = N3.frac (-10233787914364573392468355625028517149277497485769915815805803092613539016118807385866553732412050487601447416694522716862900643807664344) (64776923339008964869626384961379063083361790182886798225795501626696585813120926420568328946672888722410627138599363206733622976708984375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2038343391465 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (5144322608084565404586751445050327499563007197986203333756226531167596484838440799594700151607621316613260857352604984754652635708765191504150390625 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (10485895991753167074305968807310874143068213397397404421607756105100971145218199872048487504467628506446902683768842425977263274408605604477910111849967041015625 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (160679864087 : Int) * (296167547103037155393049303319332514302442603593598467358511174228400310767596242440610794094766446380103034090105241021180433160202081 : Int) * (10485895991753167074305968807310874143068213397397404421607756105100971145218199872048487504467628506446902683768842425977263274408605604477910111849967041015625 : Int) = (47588161215496180713466261121840386357676461157537819518417081377690139029565926879049243564412214802362928658654437838809649088485058272534565047 : Int) * 2038343391465 * 5144322608084565404586751445050327499563007197986203333756226531167596484838440799594700151607621316613260857352604984754652635708765191504150390625 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G011082P00LogY) * q11EdgeS005G011082P00LogP6) = N3.frac (47588161215496180713466261121840386357676461157537819518417081377690139029565926879049243564412214802362928658654437838809649088485058272534565047) (10485895991753167074305968807310874143068213397397404421607756105100971145218199872048487504467628506446902683768842425977263274408605604477910111849967041015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2038343391465 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (2038343391465 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (4154843781529038234846225 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-160679864087 : Int) * (-160679864087 : Int) * (4154843781529038234846225 : Int) = (25818018723016792343569 : Int) * 2038343391465 * 2038343391465 := by decide +kernel
  have hBridge37 : (q11EdgeS005G011082P00LogY * q11EdgeS005G011082P00LogY) = N3.frac (25818018723016792343569) (4154843781529038234846225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G011082P00LogY ^ 2) = (q11EdgeS005G011082P00LogY * q11EdgeS005G011082P00LogY) := pow_two q11EdgeS005G011082P00LogY
  have hBridge39 : (q11EdgeS005G011082P00LogY ^ 2) = N3.frac (25818018723016792343569) (4154843781529038234846225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (4154843781529038234846225 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (4154843781529038234846225 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 4154843781529038234846225 - (25818018723016792343569 : Int) * 1) * (4154843781529038234846225 : Int) = (4129025762806021442502656 : Int) * 1 * 4154843781529038234846225 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G011082P00LogY ^ 2)) = N3.frac (4129025762806021442502656) (4154843781529038234846225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (10485895991753167074305968807310874143068213397397404421607756105100971145218199872048487504467628506446902683768842425977263274408605604477910111849967041015625 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (4154843781529038234846225 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (10420737089691376546216842261564935749556445667238395015642117558255752781054629127444299256147993911809515442462917177925777529723876735383597639270400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (4129025762806021442502656 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (47588161215496180713466261121840386357676461157537819518417081377690139029565926879049243564412214802362928658654437838809649088485058272534565047 : Int) * 4154843781529038234846225 * (10420737089691376546216842261564935749556445667238395015642117558255752781054629127444299256147993911809515442462917177925777529723876735383597639270400000000000 : Int) = (47588161215496180713466261121840386357676461157537819518417081377690139029565926879049243564412214802362928658654437838809649088485058272534565047 : Int) * 10485895991753167074305968807310874143068213397397404421607756105100971145218199872048487504467628506446902683768842425977263274408605604477910111849967041015625 * (4129025762806021442502656 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G011082P00LogY) * q11EdgeS005G011082P00LogP6) / ((1 : Rat) - (q11EdgeS005G011082P00LogY ^ 2))) = N3.frac (47588161215496180713466261121840386357676461157537819518417081377690139029565926879049243564412214802362928658654437838809649088485058272534565047) (10420737089691376546216842261564935749556445667238395015642117558255752781054629127444299256147993911809515442462917177925777529723876735383597639270400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (10420737089691376546216842261564935749556445667238395015642117558255752781054629127444299256147993911809515442462917177925777529723876735383597639270400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (5210368544845688273108421130782467874778222833619197507821058779127876390527314563722149628073996955904757721231458588962888764861938367691798819635200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (47588161215496180713466261121840386357676461157537819518417081377690139029565926879049243564412214802362928658654437838809649088485058272534565047 : Int) * (5210368544845688273108421130782467874778222833619197507821058779127876390527314563722149628073996955904757721231458588962888764861938367691798819635200000000000 : Int) = (47588161215496180713466261121840386357676461157537819518417081377690139029565926879049243564412214802362928658654437838809649088485058272534565047 : Int) * 1 * 10420737089691376546216842261564935749556445667238395015642117558255752781054629127444299256147993911809515442462917177925777529723876735383597639270400000000000 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G011082P00LogY) * q11EdgeS005G011082P00LogP6) / ((1 : Rat) - (q11EdgeS005G011082P00LogY ^ 2)))) = N3.frac (47588161215496180713466261121840386357676461157537819518417081377690139029565926879049243564412214802362928658654437838809649088485058272534565047) (5210368544845688273108421130782467874778222833619197507821058779127876390527314563722149628073996955904757721231458588962888764861938367691798819635200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G011082P00LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G011082P00LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G011082P00LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G011082P00LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((469415881845 : Int) * 1099511627776 - (938831763689 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G011082P00LogUp - q11EdgeS005G011082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (938831763689 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (938831763689 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (938831763689 : Int) = (1 : Int) * 1099511627776 * (938831763689 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G011082P00LogUp - q11EdgeS005G011082P00LogDown) / q11EdgeS005G011082P00LogDown) = N3.frac (1) (938831763689) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (64776923339008964869626384961379063083361790182886798225795501626696585813120926420568328946672888722410627138599363206733622976708984375 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (5210368544845688273108421130782467874778222833619197507821058779127876390527314563722149628073996955904757721231458588962888764861938367691798819635200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (80239675590623599405869685414050005271584631637735641620444305198569296414120644281321104272339553120933268906964462270028486978873850862453701822382080000000000 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-10233787914364573392468355625028517149277497485769915815805803092613539016118807385866553732412050487601447416694522716862900643807664344 : Int) * 5210368544845688273108421130782467874778222833619197507821058779127876390527314563722149628073996955904757721231458588962888764861938367691798819635200000000000 - (47588161215496180713466261121840386357676461157537819518417081377690139029565926879049243564412214802362928658654437838809649088485058272534565047 : Int) * 64776923339008964869626384961379063083361790182886798225795501626696585813120926420568328946672888722410627138599363206733622976708984375) * (80239675590623599405869685414050005271584631637735641620444305198569296414120644281321104272339553120933268906964462270028486978873850862453701822382080000000000 : Int) = (-12676672184852000626075906042057599651654613518291185089257509950655224756813054920573545863908708208412017791247756369163814020371265694621017759662391845251023 : Int) * 64776923339008964869626384961379063083361790182886798225795501626696585813120926420568328946672888722410627138599363206733622976708984375 * 5210368544845688273108421130782467874778222833619197507821058779127876390527314563722149628073996955904757721231458588962888764861938367691798819635200000000000 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G011082P00LogY * q11EdgeS005G011082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G011082P00LogY) * q11EdgeS005G011082P00LogP6) / ((1 : Rat) - (q11EdgeS005G011082P00LogY ^ 2))))) = N3.frac (-12676672184852000626075906042057599651654613518291185089257509950655224756813054920573545863908708208412017791247756369163814020371265694621017759662391845251023) (80239675590623599405869685414050005271584631637735641620444305198569296414120644281321104272339553120933268906964462270028486978873850862453701822382080000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G011082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (80239675590623599405869685414050005271584631637735641620444305198569296414120644281321104272339553120933268906964462270028486978873850862453701822382080000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (3917952909698417939739730733107910413651593341686310625998257089773891426470734584048882044547829742233069770847874134278734715765324749143247159296000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-12676672184852000626075906042057599651654613518291185089257509950655224756813054920573545863908708208412017791247756369163814020371265694621017759662391845251023 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 80239675590623599405869685414050005271584631637735641620444305198569296414120644281321104272339553120933268906964462270028486978873850862453701822382080000000000) * (3917952909698417939739730733107910413651593341686310625998257089773891426470734584048882044547829742233069770847874134278734715765324749143247159296000000000000000000000 : Int) = (2096739878898115806624207785326184191722660644221288777623922941660211564191760163531644383155329217047381261063712416574331614292772800450156616331521394729207400468557 : Int) * 80239675590623599405869685414050005271584631637735641620444305198569296414120644281321104272339553120933268906964462270028486978873850862453701822382080000000000 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G011082P00LogY * q11EdgeS005G011082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G011082P00LogY) * q11EdgeS005G011082P00LogP6) / ((1 : Rat) - (q11EdgeS005G011082P00LogY ^ 2))))) + ((q11EdgeS005G011082P00LogK : Rat) * L2.lo)) = N3.frac (2096739878898115806624207785326184191722660644221288777623922941660211564191760163531644383155329217047381261063712416574331614292772800450156616331521394729207400468557) (3917952909698417939739730733107910413651593341686310625998257089773891426470734584048882044547829742233069770847874134278734715765324749143247159296000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (64776923339008964869626384961379063083361790182886798225795501626696585813120926420568328946672888722410627138599363206733622976708984375 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (5210368544845688273108421130782467874778222833619197507821058779127876390527314563722149628073996955904757721231458588962888764861938367691798819635200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (401198377953117997029348427070250026357923158188678208102221525992846482070603221406605521361697765604666344534822311350142434894369254312268509111910400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-10233787914364573392468355625028517149277497485769915815805803092613539016118807385866553732412050487601447416694522716862900643807664344 : Int) * 5210368544845688273108421130782467874778222833619197507821058779127876390527314563722149628073996955904757721231458588962888764861938367691798819635200000000000 + (47588161215496180713466261121840386357676461157537819518417081377690139029565926879049243564412214802362928658654437838809649088485058272534565047 : Int) * 64776923339008964869626384961379063083361790182886798225795501626696585813120926420568328946672888722410627138599363206733622976708984375) * (401198377953117997029348427070250026357923158188678208102221525992846482070603221406605521361697765604666344534822311350142434894369254312268509111910400000000000 : Int) = (-63383360924252674553552343798458124454060304171956843271269288929070287553533110321457176166804167458551169475159217954805637318429151787145462099337988903237877 : Int) * 64776923339008964869626384961379063083361790182886798225795501626696585813120926420568328946672888722410627138599363206733622976708984375 * 5210368544845688273108421130782467874778222833619197507821058779127876390527314563722149628073996955904757721231458588962888764861938367691798819635200000000000 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G011082P00LogY * q11EdgeS005G011082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G011082P00LogY) * q11EdgeS005G011082P00LogP6) / ((1 : Rat) - (q11EdgeS005G011082P00LogY ^ 2))))) = N3.frac (-63383360924252674553552343798458124454060304171956843271269288929070287553533110321457176166804167458551169475159217954805637318429151787145462099337988903237877) (401198377953117997029348427070250026357923158188678208102221525992846482070603221406605521361697765604666344534822311350142434894369254312268509111910400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (401198377953117997029348427070250026357923158188678208102221525992846482070603221406605521361697765604666344534822311350142434894369254312268509111910400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (938831763689 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (401198377953117997029348427070250026357923158188678208102221525992846482070603221406605521361697765604666344534822311350142434894369254312268509111910400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-63383360924252674553552343798458124454060304171956843271269288929070287553533110321457176166804167458551169475159217954805637318429151787145462099337988903237877 : Int) * 938831763689 + (1 : Int) * 401198377953117997029348427070250026357923158188678208102221525992846482070603221406605521361697765604666344534822311350142434894369254312268509111910400000000000) * (401198377953117997029348427070250026357923158188678208102221525992846482070603221406605521361697765604666344534822311350142434894369254312268509111910400000000000 : Int) = (-63383360923825336671015574326203366217161238368689525802231445487534375868816704607666898616719718207388038310887703024870582996428235413126555079664388903237877 : Int) * 401198377953117997029348427070250026357923158188678208102221525992846482070603221406605521361697765604666344534822311350142434894369254312268509111910400000000000 * 938831763689 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G011082P00LogY * q11EdgeS005G011082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G011082P00LogY) * q11EdgeS005G011082P00LogP6) / ((1 : Rat) - (q11EdgeS005G011082P00LogY ^ 2))))) + ((q11EdgeS005G011082P00LogUp - q11EdgeS005G011082P00LogDown) / q11EdgeS005G011082P00LogDown)) = N3.frac (-63383360923825336671015574326203366217161238368689525802231445487534375868816704607666898616719718207388038310887703024870582996428235413126555079664388903237877) (401198377953117997029348427070250026357923158188678208102221525992846482070603221406605521361697765604666344534822311350142434894369254312268509111910400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G011082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (401198377953117997029348427070250026357923158188678208102221525992846482070603221406605521361697765604666344534822311350142434894369254312268509111910400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (3917952909698417939739730733107910413651593341686310625998257089773891426470734584048882044547829742233069770847874134278734715765324749143247159296000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-63383360923825336671015574326203366217161238368689525802231445487534375868816704607666898616719718207388038310887703024870582996428235413126555079664388903237877 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 401198377953117997029348427070250026357923158188678208102221525992846482070603221406605521361697765604666344534822311350142434894369254312268509111910400000000000) * (3917952909698417939739730733107910413651593341686310625998257089773891426470734584048882044547829742233069770847874134278734715765324749143247159296000000000000000000000 : Int) = (2096739878902360596270351869916396594438883082207974809561559928222032131802607736980801386914063846501274387691766875427389753452566895873288219393454398414065862471603 : Int) * 401198377953117997029348427070250026357923158188678208102221525992846482070603221406605521361697765604666344534822311350142434894369254312268509111910400000000000 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G011082P00LogY * q11EdgeS005G011082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G011082P00LogY) * q11EdgeS005G011082P00LogP6) / ((1 : Rat) - (q11EdgeS005G011082P00LogY ^ 2))))) + ((q11EdgeS005G011082P00LogUp - q11EdgeS005G011082P00LogDown) / q11EdgeS005G011082P00LogDown)) + ((q11EdgeS005G011082P00LogK : Rat) * L2.hi)) = N3.frac (2096739878902360596270351869916396594438883082207974809561559928222032131802607736980801386914063846501274387691766875427389753452566895873288219393454398414065862471603) (3917952909698417939739730733107910413651593341686310625998257089773891426470734584048882044547829742233069770847874134278734715765324749143247159296000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (3917952909698417939739730733107910413651593341686310625998257089773891426470734584048882044547829742233069770847874134278734715765324749143247159296000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (588416943849 : Int) * 3917952909698417939739730733107910413651593341686310625998257089773891426470734584048882044547829742233069770847874134278734715765324749143247159296000000000000000000000 ≤ (2096739878898115806624207785326184191722660644221288777623922941660211564191760163531644383155329217047381261063712416574331614292772800450156616331521394729207400468557 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (2096739878898115806624207785326184191722660644221288777623922941660211564191760163531644383155329217047381261063712416574331614292772800450156616331521394729207400468557 : Int) * 1099511627776 < ((588416943849 : Int)+1) * 3917952909698417939739730733107910413651593341686310625998257089773891426470734584048882044547829742233069770847874134278734715765324749143247159296000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G011082P00LogY * q11EdgeS005G011082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G011082P00LogY) * q11EdgeS005G011082P00LogP6) / ((1 : Rat) - (q11EdgeS005G011082P00LogY ^ 2))))) + ((q11EdgeS005G011082P00LogK : Rat) * L2.lo))) = N3.frac (588416943849) 1099511627776 := root129_rdn_cert (588416943849 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (3917952909698417939739730733107910413651593341686310625998257089773891426470734584048882044547829742233069770847874134278734715765324749143247159296000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((588416943851 : Int)-1) * 3917952909698417939739730733107910413651593341686310625998257089773891426470734584048882044547829742233069770847874134278734715765324749143247159296000000000000000000000 < (2096739878902360596270351869916396594438883082207974809561559928222032131802607736980801386914063846501274387691766875427389753452566895873288219393454398414065862471603 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (2096739878902360596270351869916396594438883082207974809561559928222032131802607736980801386914063846501274387691766875427389753452566895873288219393454398414065862471603 : Int) * 1099511627776 ≤ (588416943851 : Int) * 3917952909698417939739730733107910413651593341686310625998257089773891426470734584048882044547829742233069770847874134278734715765324749143247159296000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G011082P00LogY * q11EdgeS005G011082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G011082P00LogY) * q11EdgeS005G011082P00LogP6) / ((1 : Rat) - (q11EdgeS005G011082P00LogY ^ 2))))) + ((q11EdgeS005G011082P00LogUp - q11EdgeS005G011082P00LogDown) / q11EdgeS005G011082P00LogDown)) + ((q11EdgeS005G011082P00LogK : Rat) * L2.hi))) = N3.frac (588416943851) 1099511627776 := root129_rup_cert (588416943851 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G011082P00LogPositive.lo = N3.frac (588416943849) (1099511627776) := by simp only [q11EdgeS005G011082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G011082P00LogPositive.hi = N3.frac (588416943851) (1099511627776) := by simp only [q11EdgeS005G011082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (588416943849 : Int) * 1099511627776 = (588416943849 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G011082P00LogY * q11EdgeS005G011082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G011082P00LogY) * q11EdgeS005G011082P00LogP6) / ((1 : Rat) - (q11EdgeS005G011082P00LogY ^ 2))))) + ((q11EdgeS005G011082P00LogK : Rat) * L2.lo))) = q11EdgeS005G011082P00LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (588416943851 : Int) * 1099511627776 = (588416943851 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G011082P00LogY * q11EdgeS005G011082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G011082P00LogY) * q11EdgeS005G011082P00LogP6) / ((1 : Rat) - (q11EdgeS005G011082P00LogY ^ 2))))) + ((q11EdgeS005G011082P00LogUp - q11EdgeS005G011082P00LogDown) / q11EdgeS005G011082P00LogDown)) + ((q11EdgeS005G011082P00LogK : Rat) * L2.hi))) = q11EdgeS005G011082P00LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G011082P00LogValue : QI := ⟨((588416943849 : Rat) / 1099511627776), ((588416943851 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G011082P00LogValue_exact : logI q11EdgeS005G011082P00LogArgument = q11EdgeS005G011082P00LogValue := by
  refine q11LogI082_exact q11EdgeS005G011082P00LogArgument q11EdgeS005G011082P00LogK q11EdgeS005G011082P00LogPositive q11EdgeS005G011082P00LogValue q11EdgeS005G011082P00LogK_exact q11EdgeS005G011082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G011082P00LogArgument = N3.frac (970574745844730022278440379032196316202801) (568343690507555038615793327924970025000000) := by simp only [q11EdgeS005G011082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (568343690507555038615793327924970025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 568343690507555038615793327924970025000000 < (970574745844730022278440379032196316202801 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G011082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G011082P00LogPositive.lo = N3.frac (588416943849) (1099511627776) := by simp only [q11EdgeS005G011082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G011082P00LogPositive.hi = N3.frac (588416943851) (1099511627776) := by simp only [q11EdgeS005G011082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G011082P00LogValue.lo = N3.frac (588416943849) (1099511627776) := by simp only [q11EdgeS005G011082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G011082P00LogValue.hi = N3.frac (588416943851) (1099511627776) := by simp only [q11EdgeS005G011082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (588416943849 : Int) * 1099511627776 = (588416943849 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G011082P00LogPositive.lo = q11EdgeS005G011082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (588416943851 : Int) * 1099511627776 = (588416943851 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G011082P00LogPositive.hi = q11EdgeS005G011082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G011082P00AtanMagnitude : Rat := ((497232431753810878599 : Rat) / 850490831612500000000)
def q11EdgeS005G011082P00AtanReduced : Rat := ((497232431753810878599 : Rat) / 850490831612500000000)
def q11EdgeS005G011082P00AtanRatio : Rat := ((143974031895121757198 : Rat) / 2198214094978810878599)
def q11EdgeS005G011082P00AtanDown : Rat := ((72013514301 : Rat) / 1099511627776)
def q11EdgeS005G011082P00AtanUp : Rat := ((36006757151 : Rat) / 549755813888)
def q11EdgeS005G011082P00AtanIndex : Nat := 2
theorem q11EdgeS005G011082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G011082P00AtanArgument = q11EdgeS005G011082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS005G011082P00AtanArgument = N3.frac (497232431753810878599) (850490831612500000000) := by simp only [q11EdgeS005G011082P00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (850490831612500000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 850490831612500000000 ≤ (497232431753810878599 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G011082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G011082P00AtanMagnitude = N3.frac (497232431753810878599) (850490831612500000000) := by simp only [q11EdgeS005G011082P00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (850490831612500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (850490831612500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (497232431753810878599 : Int) * 850490831612500000000 = (497232431753810878599 : Int) * 850490831612500000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G011082P00AtanArgument = q11EdgeS005G011082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G011082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS005G011082P00AtanMagnitude = q11EdgeS005G011082P00AtanReduced := by
  have hBridge1 : q11EdgeS005G011082P00AtanMagnitude = N3.frac (497232431753810878599) (850490831612500000000) := by simp only [q11EdgeS005G011082P00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (850490831612500000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (497232431753810878599 : Int) * 1 ≤ (1 : Int) * 850490831612500000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G011082P00AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G011082P00AtanReduced = N3.frac (497232431753810878599) (850490831612500000000) := by simp only [q11EdgeS005G011082P00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (850490831612500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (850490831612500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (497232431753810878599 : Int) * 850490831612500000000 = (497232431753810878599 : Int) * 850490831612500000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G011082P00AtanMagnitude = q11EdgeS005G011082P00AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G011082P00AtanIndex_exact : atIdx q11EdgeS005G011082P00AtanReduced = q11EdgeS005G011082P00AtanIndex := by
  have hBridge1 : q11EdgeS005G011082P00AtanReduced = N3.frac (497232431753810878599) (850490831612500000000) := by simp only [q11EdgeS005G011082P00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt12 : (1 : Int) * 850490831612500000000 ≤ (497232431753810878599 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G011082P00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (850490831612500000000 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 850490831612500000000 ≤ (497232431753810878599 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G011082P00AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (850490831612500000000 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (497232431753810878599 : Int) * 8 < (5 : Int) * 850490831612500000000 := by decide +kernel
  have hBridge37 : q11EdgeS005G011082P00AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G011082P00AtanIndex]
theorem q11EdgeS005G011082P00AtanRatio_exact : (q11EdgeS005G011082P00AtanReduced - (q11EdgeS005G011082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS005G011082P00AtanReduced * ((q11EdgeS005G011082P00AtanIndex : Rat) / 4)) = q11EdgeS005G011082P00AtanRatio := by
  have hBridge1 : q11EdgeS005G011082P00AtanReduced = N3.frac (497232431753810878599) (850490831612500000000) := by simp only [q11EdgeS005G011082P00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G011082P00AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G011082P00AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G011082P00AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G011082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (850490831612500000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (850490831612500000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((497232431753810878599 : Int) * 2 - (1 : Int) * 850490831612500000000) * (850490831612500000000 : Int) = (71987015947560878599 : Int) * 850490831612500000000 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G011082P00AtanReduced - ((q11EdgeS005G011082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (71987015947560878599) (850490831612500000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (850490831612500000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1700981663225000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (497232431753810878599 : Int) * (1 : Int) * (1700981663225000000000 : Int) = (497232431753810878599 : Int) * 850490831612500000000 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G011082P00AtanReduced * ((q11EdgeS005G011082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (497232431753810878599) (1700981663225000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1700981663225000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1700981663225000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1700981663225000000000 + (497232431753810878599 : Int) * 1) * (1700981663225000000000 : Int) = (2198214094978810878599 : Int) * 1 * 1700981663225000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G011082P00AtanReduced * ((q11EdgeS005G011082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2198214094978810878599) (1700981663225000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (850490831612500000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1700981663225000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2198214094978810878599 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2198214094978810878599 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (71987015947560878599 : Int) * 1700981663225000000000 * (2198214094978810878599 : Int) = (143974031895121757198 : Int) * 850490831612500000000 * (2198214094978810878599 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G011082P00AtanReduced - ((q11EdgeS005G011082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G011082P00AtanReduced * ((q11EdgeS005G011082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (143974031895121757198) (2198214094978810878599) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G011082P00AtanRatio = N3.frac (143974031895121757198) (2198214094978810878599) := by simp only [q11EdgeS005G011082P00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (2198214094978810878599 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (2198214094978810878599 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (143974031895121757198 : Int) * 2198214094978810878599 = (143974031895121757198 : Int) * 2198214094978810878599 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G011082P00AtanReduced - ((q11EdgeS005G011082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G011082P00AtanReduced * ((q11EdgeS005G011082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G011082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G011082P00AtanDown_exact : rdn q11EdgeS005G011082P00AtanRatio = q11EdgeS005G011082P00AtanDown := by
  have hBridge1 : q11EdgeS005G011082P00AtanRatio = N3.frac (143974031895121757198) (2198214094978810878599) := by simp only [q11EdgeS005G011082P00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (2198214094978810878599 : Nat) := by decide +kernel
  have hInt3 : (72013514301 : Int) * 2198214094978810878599 ≤ (143974031895121757198 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (143974031895121757198 : Int) * 1099511627776 < ((72013514301 : Int)+1) * 2198214094978810878599 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G011082P00AtanRatio) = N3.frac (72013514301) 1099511627776 := root129_rdn_cert (72013514301 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G011082P00AtanDown = N3.frac (72013514301) (1099511627776) := by simp only [q11EdgeS005G011082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (72013514301 : Int) * 1099511627776 = (72013514301 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G011082P00AtanRatio) = q11EdgeS005G011082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G011082P00AtanUp_exact : rup q11EdgeS005G011082P00AtanRatio = q11EdgeS005G011082P00AtanUp := by
  have hBridge1 : q11EdgeS005G011082P00AtanRatio = N3.frac (143974031895121757198) (2198214094978810878599) := by simp only [q11EdgeS005G011082P00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (2198214094978810878599 : Nat) := by decide +kernel
  have hInt3 : ((72013514302 : Int)-1) * 2198214094978810878599 < (143974031895121757198 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (143974031895121757198 : Int) * 1099511627776 ≤ (72013514302 : Int) * 2198214094978810878599 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G011082P00AtanRatio) = N3.frac (72013514302) 1099511627776 := root129_rup_cert (72013514302 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G011082P00AtanUp = N3.frac (36006757151) (549755813888) := by simp only [q11EdgeS005G011082P00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (72013514302 : Int) * 549755813888 = (36006757151 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G011082P00AtanRatio) = q11EdgeS005G011082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G011082P00AtanH0 : Rat := ((992748287793088718129112501645729894450513189015804134036260855841428808302231378811339706620780401797784442676278089922917 : Rat) / (385 * 2 ^ 400))
def q11EdgeS005G011082P00AtanH1 : Rat := ((820244871934675106154987987003809213590393509057975823762306253321134821261849764740932510812581129 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS005G011082P00AtanH2 : Rat := ((135631750145144072935153564768637069706137888986353783964641501678078174677 : Rat) / (385 * 2 ^ 240))
def q11EdgeS005G011082P00AtanH3 : Rat := ((16023067860914250866283057080680920498468684770615 : Rat) / (77 * 2 ^ 160))
def q11EdgeS005G011082P00AtanH4 : Rat := ((13251510499583097938100527 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G011082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G011082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G011082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G011082P00AtanP1 : Rat := ((5185946241980331518601 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G011082P00AtanP2 : Rat := ((26894038424709923189606404944044542808997201 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G011082P00AtanP3 : Rat := ((139471037500299061210747590792472524735153956588402421342288435801 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G011082P00AtanP4 : Rat := ((723289302789773806855230574938415940130137896939084734747181062798956849130355225834401 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G011082P00AtanP5 : Rat := ((3750939441667201587492900493217828004901753308084055068216459085574356493566380317877249139185455639677193001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G011082P00AtanP6 : Rat := ((19452170301409827004678034714510954245027192371499982185375661683943383367748603407113180376202620233782287240384321725095298511601 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G011082P00AtanH6_exact : hsum (-q11EdgeS005G011082P00AtanDown ^ 2) 6 0 = q11EdgeS005G011082P00AtanH6 := by
  have hBridge1 : q11EdgeS005G011082P00AtanDown = N3.frac (72013514301) (1099511627776) := by simp only [q11EdgeS005G011082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (72013514301 : Int) * (72013514301 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5185946241980331518601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G011082P00AtanDown * q11EdgeS005G011082P00AtanDown) = N3.frac (5185946241980331518601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082P00AtanDown ^ 2) = (q11EdgeS005G011082P00AtanDown * q11EdgeS005G011082P00AtanDown) := pow_two q11EdgeS005G011082P00AtanDown
  have hBridge8 : (q11EdgeS005G011082P00AtanDown ^ 2) = N3.frac (5185946241980331518601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G011082P00AtanDown ^ 2)) = N3.frac (-5185946241980331518601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5185946241980331518601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G011082P00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G011082P00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G011082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G011082P00AtanH5_exact : hsum (-q11EdgeS005G011082P00AtanDown ^ 2) 5 1 = q11EdgeS005G011082P00AtanH5 := by
  have hBridge1 : q11EdgeS005G011082P00AtanDown = N3.frac (72013514301) (1099511627776) := by simp only [q11EdgeS005G011082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (72013514301 : Int) * (72013514301 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5185946241980331518601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G011082P00AtanDown * q11EdgeS005G011082P00AtanDown) = N3.frac (5185946241980331518601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082P00AtanDown ^ 2) = (q11EdgeS005G011082P00AtanDown * q11EdgeS005G011082P00AtanDown) := pow_two q11EdgeS005G011082P00AtanDown
  have hBridge8 : (q11EdgeS005G011082P00AtanDown ^ 2) = N3.frac (5185946241980331518601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G011082P00AtanDown ^ 2)) = N3.frac (-5185946241980331518601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5185946241980331518601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G011082P00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G011082P00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G011082P00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G011082P00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-5185946241980331518601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G011082P00AtanDown ^ 2)) * q11EdgeS005G011082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G011082P00AtanDown ^ 2)) * q11EdgeS005G011082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G011082P00AtanDown ^ 2)) * q11EdgeS005G011082P00AtanH6)) = q11EdgeS005G011082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G011082P00AtanDown ^ 2) 5 0 q11EdgeS005G011082P00AtanH6 q11EdgeS005G011082P00AtanH5 q11EdgeS005G011082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_2eec1f26009c33fb : q11EdgeS005G011082P00AtanH4 = N3.frac (13251510499583097938100527) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G011082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082P00AtanH4_exact : hsum (-q11EdgeS005G011082P00AtanDown ^ 2) 4 2 = q11EdgeS005G011082P00AtanH4 := by
  have hBridge1 : q11EdgeS005G011082P00AtanDown = N3.frac (72013514301) (1099511627776) := by simp only [q11EdgeS005G011082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (72013514301 : Int) * (72013514301 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5185946241980331518601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G011082P00AtanDown * q11EdgeS005G011082P00AtanDown) = N3.frac (5185946241980331518601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082P00AtanDown ^ 2) = (q11EdgeS005G011082P00AtanDown * q11EdgeS005G011082P00AtanDown) := pow_two q11EdgeS005G011082P00AtanDown
  have hBridge8 : (q11EdgeS005G011082P00AtanDown ^ 2) = N3.frac (5185946241980331518601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G011082P00AtanDown ^ 2)) = N3.frac (-5185946241980331518601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5185946241980331518601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G011082P00AtanH4 = N3.frac (13251510499583097938100527) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2eec1f26009c33fb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G011082P00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G011082P00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-5185946241980331518601 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-5185946241980331518601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G011082P00AtanDown ^ 2)) * q11EdgeS005G011082P00AtanH5) = N3.frac (-5185946241980331518601) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-5185946241980331518601 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13251510499583097938100527 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G011082P00AtanDown ^ 2)) * q11EdgeS005G011082P00AtanH5)) = N3.frac (13251510499583097938100527) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13251510499583097938100527 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13251510499583097938100527 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G011082P00AtanDown ^ 2)) * q11EdgeS005G011082P00AtanH5)) = q11EdgeS005G011082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G011082P00AtanDown ^ 2) 4 1 q11EdgeS005G011082P00AtanH5 q11EdgeS005G011082P00AtanH4 q11EdgeS005G011082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_38ac7c41326bbb0d : q11EdgeS005G011082P00AtanH3 = N3.frac (16023067860914250866283057080680920498468684770615) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G011082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082P00AtanH3_exact : hsum (-q11EdgeS005G011082P00AtanDown ^ 2) 3 3 = q11EdgeS005G011082P00AtanH3 := by
  have hBridge1 : q11EdgeS005G011082P00AtanDown = N3.frac (72013514301) (1099511627776) := by simp only [q11EdgeS005G011082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (72013514301 : Int) * (72013514301 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5185946241980331518601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G011082P00AtanDown * q11EdgeS005G011082P00AtanDown) = N3.frac (5185946241980331518601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082P00AtanDown ^ 2) = (q11EdgeS005G011082P00AtanDown * q11EdgeS005G011082P00AtanDown) := pow_two q11EdgeS005G011082P00AtanDown
  have hBridge8 : (q11EdgeS005G011082P00AtanDown ^ 2) = N3.frac (5185946241980331518601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G011082P00AtanDown ^ 2)) = N3.frac (-5185946241980331518601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5185946241980331518601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G011082P00AtanH3 = N3.frac (16023067860914250866283057080680920498468684770615) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_38ac7c41326bbb0d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G011082P00AtanH4 = N3.frac (13251510499583097938100527) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2eec1f26009c33fb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-5185946241980331518601 : Int) * (13251510499583097938100527 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-7635735675097319136782297028313245392367600303 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G011082P00AtanDown ^ 2)) * q11EdgeS005G011082P00AtanH4) = N3.frac (-7635735675097319136782297028313245392367600303) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-7635735675097319136782297028313245392367600303 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16023067860914250866283057080680920498468684770615 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G011082P00AtanDown ^ 2)) * q11EdgeS005G011082P00AtanH4)) = N3.frac (16023067860914250866283057080680920498468684770615) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16023067860914250866283057080680920498468684770615 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16023067860914250866283057080680920498468684770615 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G011082P00AtanDown ^ 2)) * q11EdgeS005G011082P00AtanH4)) = q11EdgeS005G011082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G011082P00AtanDown ^ 2) 3 2 q11EdgeS005G011082P00AtanH4 q11EdgeS005G011082P00AtanH3 q11EdgeS005G011082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ad6e0ca76a29211e : q11EdgeS005G011082P00AtanH2 = N3.frac (135631750145144072935153564768637069706137888986353783964641501678078174677) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G011082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082P00AtanH2_exact : hsum (-q11EdgeS005G011082P00AtanDown ^ 2) 2 4 = q11EdgeS005G011082P00AtanH2 := by
  have hBridge1 : q11EdgeS005G011082P00AtanDown = N3.frac (72013514301) (1099511627776) := by simp only [q11EdgeS005G011082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (72013514301 : Int) * (72013514301 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5185946241980331518601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G011082P00AtanDown * q11EdgeS005G011082P00AtanDown) = N3.frac (5185946241980331518601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082P00AtanDown ^ 2) = (q11EdgeS005G011082P00AtanDown * q11EdgeS005G011082P00AtanDown) := pow_two q11EdgeS005G011082P00AtanDown
  have hBridge8 : (q11EdgeS005G011082P00AtanDown ^ 2) = N3.frac (5185946241980331518601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G011082P00AtanDown ^ 2)) = N3.frac (-5185946241980331518601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5185946241980331518601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G011082P00AtanH2 = N3.frac (135631750145144072935153564768637069706137888986353783964641501678078174677) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ad6e0ca76a29211e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G011082P00AtanH3 = N3.frac (16023067860914250866283057080680920498468684770615) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_38ac7c41326bbb0d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-5185946241980331518601 : Int) * (16023067860914250866283057080680920498468684770615 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-83094768558304088552068557713531202515674214613775162144435164290709615 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G011082P00AtanDown ^ 2)) * q11EdgeS005G011082P00AtanH3) = N3.frac (-83094768558304088552068557713531202515674214613775162144435164290709615) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-83094768558304088552068557713531202515674214613775162144435164290709615 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135631750145144072935153564768637069706137888986353783964641501678078174677 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G011082P00AtanDown ^ 2)) * q11EdgeS005G011082P00AtanH3)) = N3.frac (135631750145144072935153564768637069706137888986353783964641501678078174677) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135631750145144072935153564768637069706137888986353783964641501678078174677 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135631750145144072935153564768637069706137888986353783964641501678078174677 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G011082P00AtanDown ^ 2)) * q11EdgeS005G011082P00AtanH3)) = q11EdgeS005G011082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G011082P00AtanDown ^ 2) 2 3 q11EdgeS005G011082P00AtanH3 q11EdgeS005G011082P00AtanH2 q11EdgeS005G011082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_318dde36cbbcb613 : q11EdgeS005G011082P00AtanH1 = N3.frac (820244871934675106154987987003809213590393509057975823762306253321134821261849764740932510812581129) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G011082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082P00AtanH1_exact : hsum (-q11EdgeS005G011082P00AtanDown ^ 2) 1 5 = q11EdgeS005G011082P00AtanH1 := by
  have hBridge1 : q11EdgeS005G011082P00AtanDown = N3.frac (72013514301) (1099511627776) := by simp only [q11EdgeS005G011082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (72013514301 : Int) * (72013514301 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5185946241980331518601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G011082P00AtanDown * q11EdgeS005G011082P00AtanDown) = N3.frac (5185946241980331518601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082P00AtanDown ^ 2) = (q11EdgeS005G011082P00AtanDown * q11EdgeS005G011082P00AtanDown) := pow_two q11EdgeS005G011082P00AtanDown
  have hBridge8 : (q11EdgeS005G011082P00AtanDown ^ 2) = N3.frac (5185946241980331518601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G011082P00AtanDown ^ 2)) = N3.frac (-5185946241980331518601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5185946241980331518601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G011082P00AtanH1 = N3.frac (820244871934675106154987987003809213590393509057975823762306253321134821261849764740932510812581129) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_318dde36cbbcb613
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G011082P00AtanH2 = N3.frac (135631750145144072935153564768637069706137888986353783964641501678078174677) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ad6e0ca76a29211e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-5185946241980331518601 : Int) * (135631750145144072935153564768637069706137888986353783964641501678078174677 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-703378964958425189031789957156116843882577349778497555768255230139924387898949005969297552666877 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G011082P00AtanDown ^ 2)) * q11EdgeS005G011082P00AtanH2) = N3.frac (-703378964958425189031789957156116843882577349778497555768255230139924387898949005969297552666877) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-703378964958425189031789957156116843882577349778497555768255230139924387898949005969297552666877 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (820244871934675106154987987003809213590393509057975823762306253321134821261849764740932510812581129 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G011082P00AtanDown ^ 2)) * q11EdgeS005G011082P00AtanH2)) = N3.frac (820244871934675106154987987003809213590393509057975823762306253321134821261849764740932510812581129) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (820244871934675106154987987003809213590393509057975823762306253321134821261849764740932510812581129 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (820244871934675106154987987003809213590393509057975823762306253321134821261849764740932510812581129 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G011082P00AtanDown ^ 2)) * q11EdgeS005G011082P00AtanH2)) = q11EdgeS005G011082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G011082P00AtanDown ^ 2) 1 4 q11EdgeS005G011082P00AtanH2 q11EdgeS005G011082P00AtanH1 q11EdgeS005G011082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_cca1d3225f94b167 : q11EdgeS005G011082P00AtanH0 = N3.frac (992748287793088718129112501645729894450513189015804134036260855841428808302231378811339706620780401797784442676278089922917) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G011082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082P00AtanH0_exact : hsum (-q11EdgeS005G011082P00AtanDown ^ 2) 0 6 = q11EdgeS005G011082P00AtanH0 := by
  have hBridge1 : q11EdgeS005G011082P00AtanDown = N3.frac (72013514301) (1099511627776) := by simp only [q11EdgeS005G011082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (72013514301 : Int) * (72013514301 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5185946241980331518601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G011082P00AtanDown * q11EdgeS005G011082P00AtanDown) = N3.frac (5185946241980331518601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082P00AtanDown ^ 2) = (q11EdgeS005G011082P00AtanDown * q11EdgeS005G011082P00AtanDown) := pow_two q11EdgeS005G011082P00AtanDown
  have hBridge8 : (q11EdgeS005G011082P00AtanDown ^ 2) = N3.frac (5185946241980331518601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G011082P00AtanDown ^ 2)) = N3.frac (-5185946241980331518601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5185946241980331518601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G011082P00AtanH0 = N3.frac (992748287793088718129112501645729894450513189015804134036260855841428808302231378811339706620780401797784442676278089922917) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cca1d3225f94b167
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G011082P00AtanH1 = N3.frac (820244871934675106154987987003809213590393509057975823762306253321134821261849764740932510812581129) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_318dde36cbbcb613
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-5185946241980331518601 : Int) * (820244871934675106154987987003809213590393509057975823762306253321134821261849764740932510812581129 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-1417915270371088888416379575429677166423541223446918403542996426720526174252481121073754392072663305038278533229695026843 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G011082P00AtanDown ^ 2)) * q11EdgeS005G011082P00AtanH1) = N3.frac (-1417915270371088888416379575429677166423541223446918403542996426720526174252481121073754392072663305038278533229695026843) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-1417915270371088888416379575429677166423541223446918403542996426720526174252481121073754392072663305038278533229695026843 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (992748287793088718129112501645729894450513189015804134036260855841428808302231378811339706620780401797784442676278089922917 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G011082P00AtanDown ^ 2)) * q11EdgeS005G011082P00AtanH1)) = N3.frac (992748287793088718129112501645729894450513189015804134036260855841428808302231378811339706620780401797784442676278089922917) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (992748287793088718129112501645729894450513189015804134036260855841428808302231378811339706620780401797784442676278089922917 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (992748287793088718129112501645729894450513189015804134036260855841428808302231378811339706620780401797784442676278089922917 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G011082P00AtanDown ^ 2)) * q11EdgeS005G011082P00AtanH1)) = q11EdgeS005G011082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G011082P00AtanDown ^ 2) 0 5 q11EdgeS005G011082P00AtanH1 q11EdgeS005G011082P00AtanH0 q11EdgeS005G011082P00AtanH1_exact hBridge33
theorem q11EdgeS005G011082P00AtanP0_exact : (q11EdgeS005G011082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G011082P00AtanP0 := by
  have hBridge1 : q11EdgeS005G011082P00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G011082P00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G011082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_137cebe5795abf54 : q11EdgeS005G011082P00AtanP1 = N3.frac (5185946241980331518601) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G011082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082P00AtanP1_exact : (q11EdgeS005G011082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G011082P00AtanP1 := by
  have hBridge1 : q11EdgeS005G011082P00AtanP1 = N3.frac (5185946241980331518601) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_137cebe5795abf54
  have hBridge2 : q11EdgeS005G011082P00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G011082P00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G011082P00AtanDown = N3.frac (72013514301) (1099511627776) := by simp only [q11EdgeS005G011082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (72013514301 : Int) * (72013514301 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5185946241980331518601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G011082P00AtanDown * q11EdgeS005G011082P00AtanDown) = N3.frac (5185946241980331518601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082P00AtanDown ^ 2) = (q11EdgeS005G011082P00AtanDown * q11EdgeS005G011082P00AtanDown) := pow_two q11EdgeS005G011082P00AtanDown
  have hBridge10 : (q11EdgeS005G011082P00AtanDown ^ 2) = N3.frac (5185946241980331518601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (5185946241980331518601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5185946241980331518601 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G011082P00AtanP0 * (q11EdgeS005G011082P00AtanDown ^ 2)) = N3.frac (5185946241980331518601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5185946241980331518601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (5185946241980331518601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G011082P00AtanP0 * (q11EdgeS005G011082P00AtanDown ^ 2)) = q11EdgeS005G011082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082P00AtanDown ^ 2) 0 q11EdgeS005G011082P00AtanP0 q11EdgeS005G011082P00AtanP1 q11EdgeS005G011082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c8744a265e322491 : q11EdgeS005G011082P00AtanP2 = N3.frac (26894038424709923189606404944044542808997201) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G011082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082P00AtanP2_exact : (q11EdgeS005G011082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G011082P00AtanP2 := by
  have hBridge1 : q11EdgeS005G011082P00AtanP2 = N3.frac (26894038424709923189606404944044542808997201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c8744a265e322491
  have hBridge2 : q11EdgeS005G011082P00AtanP1 = N3.frac (5185946241980331518601) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_137cebe5795abf54
  have hBridge3 : q11EdgeS005G011082P00AtanDown = N3.frac (72013514301) (1099511627776) := by simp only [q11EdgeS005G011082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (72013514301 : Int) * (72013514301 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5185946241980331518601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G011082P00AtanDown * q11EdgeS005G011082P00AtanDown) = N3.frac (5185946241980331518601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082P00AtanDown ^ 2) = (q11EdgeS005G011082P00AtanDown * q11EdgeS005G011082P00AtanDown) := pow_two q11EdgeS005G011082P00AtanDown
  have hBridge10 : (q11EdgeS005G011082P00AtanDown ^ 2) = N3.frac (5185946241980331518601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5185946241980331518601 : Int) * (5185946241980331518601 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (26894038424709923189606404944044542808997201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G011082P00AtanP1 * (q11EdgeS005G011082P00AtanDown ^ 2)) = N3.frac (26894038424709923189606404944044542808997201) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (26894038424709923189606404944044542808997201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (26894038424709923189606404944044542808997201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G011082P00AtanP1 * (q11EdgeS005G011082P00AtanDown ^ 2)) = q11EdgeS005G011082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082P00AtanDown ^ 2) 1 q11EdgeS005G011082P00AtanP1 q11EdgeS005G011082P00AtanP2 q11EdgeS005G011082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_7209ec5c7740523f : q11EdgeS005G011082P00AtanP3 = N3.frac (139471037500299061210747590792472524735153956588402421342288435801) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G011082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082P00AtanP3_exact : (q11EdgeS005G011082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G011082P00AtanP3 := by
  have hBridge1 : q11EdgeS005G011082P00AtanP3 = N3.frac (139471037500299061210747590792472524735153956588402421342288435801) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7209ec5c7740523f
  have hBridge2 : q11EdgeS005G011082P00AtanP2 = N3.frac (26894038424709923189606404944044542808997201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c8744a265e322491
  have hBridge3 : q11EdgeS005G011082P00AtanDown = N3.frac (72013514301) (1099511627776) := by simp only [q11EdgeS005G011082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (72013514301 : Int) * (72013514301 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5185946241980331518601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G011082P00AtanDown * q11EdgeS005G011082P00AtanDown) = N3.frac (5185946241980331518601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082P00AtanDown ^ 2) = (q11EdgeS005G011082P00AtanDown * q11EdgeS005G011082P00AtanDown) := pow_two q11EdgeS005G011082P00AtanDown
  have hBridge10 : (q11EdgeS005G011082P00AtanDown ^ 2) = N3.frac (5185946241980331518601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (26894038424709923189606404944044542808997201 : Int) * (5185946241980331518601 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (139471037500299061210747590792472524735153956588402421342288435801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G011082P00AtanP2 * (q11EdgeS005G011082P00AtanDown ^ 2)) = N3.frac (139471037500299061210747590792472524735153956588402421342288435801) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (139471037500299061210747590792472524735153956588402421342288435801 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (139471037500299061210747590792472524735153956588402421342288435801 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G011082P00AtanP2 * (q11EdgeS005G011082P00AtanDown ^ 2)) = q11EdgeS005G011082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082P00AtanDown ^ 2) 2 q11EdgeS005G011082P00AtanP2 q11EdgeS005G011082P00AtanP3 q11EdgeS005G011082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c5278ee73a5165f2 : q11EdgeS005G011082P00AtanP4 = N3.frac (723289302789773806855230574938415940130137896939084734747181062798956849130355225834401) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G011082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082P00AtanP4_exact : (q11EdgeS005G011082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G011082P00AtanP4 := by
  have hBridge1 : q11EdgeS005G011082P00AtanP4 = N3.frac (723289302789773806855230574938415940130137896939084734747181062798956849130355225834401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c5278ee73a5165f2
  have hBridge2 : q11EdgeS005G011082P00AtanP3 = N3.frac (139471037500299061210747590792472524735153956588402421342288435801) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7209ec5c7740523f
  have hBridge3 : q11EdgeS005G011082P00AtanDown = N3.frac (72013514301) (1099511627776) := by simp only [q11EdgeS005G011082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (72013514301 : Int) * (72013514301 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5185946241980331518601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G011082P00AtanDown * q11EdgeS005G011082P00AtanDown) = N3.frac (5185946241980331518601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082P00AtanDown ^ 2) = (q11EdgeS005G011082P00AtanDown * q11EdgeS005G011082P00AtanDown) := pow_two q11EdgeS005G011082P00AtanDown
  have hBridge10 : (q11EdgeS005G011082P00AtanDown ^ 2) = N3.frac (5185946241980331518601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (139471037500299061210747590792472524735153956588402421342288435801 : Int) * (5185946241980331518601 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (723289302789773806855230574938415940130137896939084734747181062798956849130355225834401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G011082P00AtanP3 * (q11EdgeS005G011082P00AtanDown ^ 2)) = N3.frac (723289302789773806855230574938415940130137896939084734747181062798956849130355225834401) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (723289302789773806855230574938415940130137896939084734747181062798956849130355225834401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (723289302789773806855230574938415940130137896939084734747181062798956849130355225834401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G011082P00AtanP3 * (q11EdgeS005G011082P00AtanDown ^ 2)) = q11EdgeS005G011082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082P00AtanDown ^ 2) 3 q11EdgeS005G011082P00AtanP3 q11EdgeS005G011082P00AtanP4 q11EdgeS005G011082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c432230d2b20f42e : q11EdgeS005G011082P00AtanP5 = N3.frac (3750939441667201587492900493217828004901753308084055068216459085574356493566380317877249139185455639677193001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G011082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082P00AtanP5_exact : (q11EdgeS005G011082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G011082P00AtanP5 := by
  have hBridge1 : q11EdgeS005G011082P00AtanP5 = N3.frac (3750939441667201587492900493217828004901753308084055068216459085574356493566380317877249139185455639677193001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c432230d2b20f42e
  have hBridge2 : q11EdgeS005G011082P00AtanP4 = N3.frac (723289302789773806855230574938415940130137896939084734747181062798956849130355225834401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c5278ee73a5165f2
  have hBridge3 : q11EdgeS005G011082P00AtanDown = N3.frac (72013514301) (1099511627776) := by simp only [q11EdgeS005G011082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (72013514301 : Int) * (72013514301 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5185946241980331518601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G011082P00AtanDown * q11EdgeS005G011082P00AtanDown) = N3.frac (5185946241980331518601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082P00AtanDown ^ 2) = (q11EdgeS005G011082P00AtanDown * q11EdgeS005G011082P00AtanDown) := pow_two q11EdgeS005G011082P00AtanDown
  have hBridge10 : (q11EdgeS005G011082P00AtanDown ^ 2) = N3.frac (5185946241980331518601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (723289302789773806855230574938415940130137896939084734747181062798956849130355225834401 : Int) * (5185946241980331518601 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (3750939441667201587492900493217828004901753308084055068216459085574356493566380317877249139185455639677193001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G011082P00AtanP4 * (q11EdgeS005G011082P00AtanDown ^ 2)) = N3.frac (3750939441667201587492900493217828004901753308084055068216459085574356493566380317877249139185455639677193001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3750939441667201587492900493217828004901753308084055068216459085574356493566380317877249139185455639677193001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (3750939441667201587492900493217828004901753308084055068216459085574356493566380317877249139185455639677193001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G011082P00AtanP4 * (q11EdgeS005G011082P00AtanDown ^ 2)) = q11EdgeS005G011082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082P00AtanDown ^ 2) 4 q11EdgeS005G011082P00AtanP4 q11EdgeS005G011082P00AtanP5 q11EdgeS005G011082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_5a38415347ea5bc9 : q11EdgeS005G011082P00AtanP6 = N3.frac (19452170301409827004678034714510954245027192371499982185375661683943383367748603407113180376202620233782287240384321725095298511601) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G011082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082P00AtanP6_exact : (q11EdgeS005G011082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G011082P00AtanP6 := by
  have hBridge1 : q11EdgeS005G011082P00AtanP6 = N3.frac (19452170301409827004678034714510954245027192371499982185375661683943383367748603407113180376202620233782287240384321725095298511601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_5a38415347ea5bc9
  have hBridge2 : q11EdgeS005G011082P00AtanP5 = N3.frac (3750939441667201587492900493217828004901753308084055068216459085574356493566380317877249139185455639677193001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c432230d2b20f42e
  have hBridge3 : q11EdgeS005G011082P00AtanDown = N3.frac (72013514301) (1099511627776) := by simp only [q11EdgeS005G011082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (72013514301 : Int) * (72013514301 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5185946241980331518601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G011082P00AtanDown * q11EdgeS005G011082P00AtanDown) = N3.frac (5185946241980331518601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082P00AtanDown ^ 2) = (q11EdgeS005G011082P00AtanDown * q11EdgeS005G011082P00AtanDown) := pow_two q11EdgeS005G011082P00AtanDown
  have hBridge10 : (q11EdgeS005G011082P00AtanDown ^ 2) = N3.frac (5185946241980331518601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3750939441667201587492900493217828004901753308084055068216459085574356493566380317877249139185455639677193001 : Int) * (5185946241980331518601 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (19452170301409827004678034714510954245027192371499982185375661683943383367748603407113180376202620233782287240384321725095298511601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G011082P00AtanP5 * (q11EdgeS005G011082P00AtanDown ^ 2)) = N3.frac (19452170301409827004678034714510954245027192371499982185375661683943383367748603407113180376202620233782287240384321725095298511601) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19452170301409827004678034714510954245027192371499982185375661683943383367748603407113180376202620233782287240384321725095298511601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (19452170301409827004678034714510954245027192371499982185375661683943383367748603407113180376202620233782287240384321725095298511601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G011082P00AtanP5 * (q11EdgeS005G011082P00AtanDown ^ 2)) = q11EdgeS005G011082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082P00AtanDown ^ 2) 5 q11EdgeS005G011082P00AtanP5 q11EdgeS005G011082P00AtanP6 q11EdgeS005G011082P00AtanP5_exact hBridge19
def q11EdgeS005G011082P00AtanSeries : QI := ⟨((1123559710128083968598670514474128138834805683546209783581065556062167798448801237429335777593269216216892383035017457259935715055880759629267676956418081461011 : Rat) / (5005 * 2 ^ 520)), ((1123559710143709398723743078861517279724508527693454441260333240419113263434219438157955479842958444072927073740835645997781594751228987225700378667199551335661 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS005G011082P00AtanShifted : QI := ⟨((866759718052509574854236060556769293844918965516411097498900746518107271579179064048680788927461454299206149857769172090627210075731397712746566588065795972109321603736275107 : Rat) / (477313995361328125 * 2 ^ 520)), ((173351943610799946399036522576820663115095949988371060827551993141274692360048685229765445582774354575327210886748793653539500008360036264878845931095648985830230838878482809 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS005G011082P00AtanPositive : QI := ⟨((866759718052509574854236060556769293844918965516411097498900746518107271579179064048680788927461454299206149857769172090627210075731397712746566588065795972109321603736275107 : Rat) / (477313995361328125 * 2 ^ 520)), ((173351943610799946399036522576820663115095949988371060827551993141274692360048685229765445582774354575327210886748793653539500008360036264878845931095648985830230838878482809 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS005G011082P00AtanValue : QI := ⟨((581696743347 : Rat) / 1099511627776), ((581696743349 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_50703a06e48470ac : q11EdgeS005G011082P00AtanSeries.lo = N3.frac (1123559710128083968598670514474128138834805683546209783581065556062167798448801237429335777593269216216892383035017457259935715055880759629267676956418081461011) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G011082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_398e58b88621f628 : q11EdgeS005G011082P00AtanSeries.hi = N3.frac (1123559710143709398723743078861517279724508527693454441260333240419113263434219438157955479842958444072927073740835645997781594751228987225700378667199551335661) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G011082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082P00AtanSeries_exact : atser q11EdgeS005G011082P00AtanRatio = q11EdgeS005G011082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G011082P00AtanRatio q11EdgeS005G011082P00AtanDown q11EdgeS005G011082P00AtanUp q11EdgeS005G011082P00AtanH0 q11EdgeS005G011082P00AtanP6 q11EdgeS005G011082P00AtanSeries
    q11EdgeS005G011082P00AtanDown_exact q11EdgeS005G011082P00AtanUp_exact q11EdgeS005G011082P00AtanH0_exact q11EdgeS005G011082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G011082P00AtanDown = N3.frac (72013514301) (1099511627776) := by simp only [q11EdgeS005G011082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G011082P00AtanUp = N3.frac (36006757151) (549755813888) := by simp only [q11EdgeS005G011082P00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G011082P00AtanH0 = N3.frac (992748287793088718129112501645729894450513189015804134036260855841428808302231378811339706620780401797784442676278089922917) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cca1d3225f94b167
  have hBridge7 : q11EdgeS005G011082P00AtanP6 = N3.frac (19452170301409827004678034714510954245027192371499982185375661683943383367748603407113180376202620233782287240384321725095298511601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_5a38415347ea5bc9
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (72013514301 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G011082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (72013514301 : Int) * (992748287793088718129112501645729894450513189015804134036260855841428808302231378811339706620780401797784442676278089922917 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (71491293020280858131952601101702655789595252073978727121435191994703232874946126928241360343704713848645276072783466942116947367136017 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G011082P00AtanDown * q11EdgeS005G011082P00AtanH0) = N3.frac (71491293020280858131952601101702655789595252073978727121435191994703232874946126928241360343704713848645276072783466942116947367136017) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (72013514301 : Int) * (19452170301409827004678034714510954245027192371499982185375661683943383367748603407113180376202620233782287240384321725095298511601 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1400819144186064057463317646814009055745422375978892071927795445733994580227689593630922340147259952279152705505906177286335269953042627905901 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G011082P00AtanDown * q11EdgeS005G011082P00AtanP6) = N3.frac (1400819144186064057463317646814009055745422375978892071927795445733994580227689593630922340147259952279152705505906177286335269953042627905901) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1400819144186064057463317646814009055745422375978892071927795445733994580227689593630922340147259952279152705505906177286335269953042627905901 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1400819144186064057463317646814009055745422375978892071927795445733994580227689593630922340147259952279152705505906177286335269953042627905901 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G011082P00AtanDown * q11EdgeS005G011082P00AtanP6) / (13 : Rat)) = N3.frac (1400819144186064057463317646814009055745422375978892071927795445733994580227689593630922340147259952279152705505906177286335269953042627905901) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((71491293020280858131952601101702655789595252073978727121435191994703232874946126928241360343704713848645276072783466942116947367136017 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1400819144186064057463317646814009055745422375978892071927795445733994580227689593630922340147259952279152705505906177286335269953042627905901 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1123559710128083968598670514474128138834805683546209783581065556062167798448801237429335777593269216216892383035017457259935715055880759629267676956418081461011 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G011082P00AtanDown * q11EdgeS005G011082P00AtanH0) - ((q11EdgeS005G011082P00AtanDown * q11EdgeS005G011082P00AtanP6) / (13 : Rat))) = N3.frac (1123559710128083968598670514474128138834805683546209783581065556062167798448801237429335777593269216216892383035017457259935715055880759629267676956418081461011) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((71491293020280858131952601101702655789595252073978727121435191994703232874946126928241360343704713848645276072783466942116947367136017 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1400819144186064057463317646814009055745422375978892071927795445733994580227689593630922340147259952279152705505906177286335269953042627905901 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1123559710128085047229411537743452385589393730333182707556295059809063182851294452605162552914256312027094296425180712207518954603637270107425540799241569004781 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G011082P00AtanDown * q11EdgeS005G011082P00AtanH0) + ((q11EdgeS005G011082P00AtanDown * q11EdgeS005G011082P00AtanP6) / (13 : Rat))) = N3.frac (1123559710128085047229411537743452385589393730333182707556295059809063182851294452605162552914256312027094296425180712207518954603637270107425540799241569004781) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((36006757151 : Int) * 1099511627776 - (72013514301 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G011082P00AtanUp - q11EdgeS005G011082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((1123559710128085047229411537743452385589393730333182707556295059809063182851294452605162552914256312027094296425180712207518954603637270107425540799241569004781 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1123559710143709398723743078861517279724508527693454441260333240419113263434219438157955479842958444072927073740835645997781594751228987225700378667199551335661 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G011082P00AtanDown * q11EdgeS005G011082P00AtanH0) + ((q11EdgeS005G011082P00AtanDown * q11EdgeS005G011082P00AtanP6) / (13 : Rat))) + (q11EdgeS005G011082P00AtanUp - q11EdgeS005G011082P00AtanDown)) = N3.frac (1123559710143709398723743078861517279724508527693454441260333240419113263434219438157955479842958444072927073740835645997781594751228987225700378667199551335661) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G011082P00AtanSeries.lo = N3.frac (1123559710128083968598670514474128138834805683546209783581065556062167798448801237429335777593269216216892383035017457259935715055880759629267676956418081461011) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_50703a06e48470ac
  have hBridge52 : q11EdgeS005G011082P00AtanSeries.hi = N3.frac (1123559710143709398723743078861517279724508527693454441260333240419113263434219438157955479842958444072927073740835645997781594751228987225700378667199551335661) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_398e58b88621f628
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (1123559710128083968598670514474128138834805683546209783581065556062167798448801237429335777593269216216892383035017457259935715055880759629267676956418081461011 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1123559710128083968598670514474128138834805683546209783581065556062167798448801237429335777593269216216892383035017457259935715055880759629267676956418081461011 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G011082P00AtanDown * q11EdgeS005G011082P00AtanH0) - ((q11EdgeS005G011082P00AtanDown * q11EdgeS005G011082P00AtanP6) / (13 : Rat))) = q11EdgeS005G011082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (1123559710143709398723743078861517279724508527693454441260333240419113263434219438157955479842958444072927073740835645997781594751228987225700378667199551335661 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1123559710143709398723743078861517279724508527693454441260333240419113263434219438157955479842958444072927073740835645997781594751228987225700378667199551335661 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G011082P00AtanDown * q11EdgeS005G011082P00AtanH0) + ((q11EdgeS005G011082P00AtanDown * q11EdgeS005G011082P00AtanP6) / (13 : Rat))) + (q11EdgeS005G011082P00AtanUp - q11EdgeS005G011082P00AtanDown)) = q11EdgeS005G011082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_6071e5bbb3983097 : q11EdgeS005G011082P00AtanShifted.lo = N3.frac (866759718052509574854236060556769293844918965516411097498900746518107271579179064048680788927461454299206149857769172090627210075731397712746566588065795972109321603736275107) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G011082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_598a0b36d1e6e0b7 : q11EdgeS005G011082P00AtanShifted.hi = N3.frac (173351943610799946399036522576820663115095949988371060827551993141274692360048685229765445582774354575327210886748793653539500008360036264878845931095648985830230838878482809) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G011082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082P00AtanShifted_exact : atanS q11EdgeS005G011082P00AtanReduced = q11EdgeS005G011082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G011082P00AtanReduced q11EdgeS005G011082P00AtanRatio q11EdgeS005G011082P00AtanIndex q11EdgeS005G011082P00AtanSeries q11EdgeS005G011082P00AtanShifted
    q11EdgeS005G011082P00AtanIndex_exact q11EdgeS005G011082P00AtanRatio_exact q11EdgeS005G011082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G011082P00AtanSeries.lo = N3.frac (1123559710128083968598670514474128138834805683546209783581065556062167798448801237429335777593269216216892383035017457259935715055880759629267676956418081461011) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_50703a06e48470ac
  have hBridge9 : q11EdgeS005G011082P00AtanSeries.hi = N3.frac (1123559710143709398723743078861517279724508527693454441260333240419113263434219438157955479842958444072927073740835645997781594751228987225700378667199551335661) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_398e58b88621f628
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((463647609000806116214 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1123559710128083968598670514474128138834805683546209783581065556062167798448801237429335777593269216216892383035017457259935715055880759629267676956418081461011 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (866759718052509574854236060556769293844918965516411097498900746518107271579179064048680788927461454299206149857769172090627210075731397712746566588065795972109321603736275107 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G011082P00AtanSeries.lo) = N3.frac (866759718052509574854236060556769293844918965516411097498900746518107271579179064048680788927461454299206149857769172090627210075731397712746566588065795972109321603736275107) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt18 : ((463647609000806116215 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1123559710143709398723743078861517279724508527693454441260333240419113263434219438157955479842958444072927073740835645997781594751228987225700378667199551335661 : Int) * 1000000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (173351943610799946399036522576820663115095949988371060827551993141274692360048685229765445582774354575327210886748793653539500008360036264878845931095648985830230838878482809 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G011082P00AtanSeries.hi) = N3.frac (173351943610799946399036522576820663115095949988371060827551993141274692360048685229765445582774354575327210886748793653539500008360036264878845931095648985830230838878482809) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G011082P00AtanShifted.lo = N3.frac (866759718052509574854236060556769293844918965516411097498900746518107271579179064048680788927461454299206149857769172090627210075731397712746566588065795972109321603736275107) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6071e5bbb3983097
  have hBridge21 : q11EdgeS005G011082P00AtanShifted.hi = N3.frac (173351943610799946399036522576820663115095949988371060827551993141274692360048685229765445582774354575327210886748793653539500008360036264878845931095648985830230838878482809) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_598a0b36d1e6e0b7
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (866759718052509574854236060556769293844918965516411097498900746518107271579179064048680788927461454299206149857769172090627210075731397712746566588065795972109321603736275107 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (866759718052509574854236060556769293844918965516411097498900746518107271579179064048680788927461454299206149857769172090627210075731397712746566588065795972109321603736275107 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G011082P00AtanSeries.lo) = q11EdgeS005G011082P00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt27 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt28 : (173351943610799946399036522576820663115095949988371060827551993141274692360048685229765445582774354575327210886748793653539500008360036264878845931095648985830230838878482809 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (173351943610799946399036522576820663115095949988371060827551993141274692360048685229765445582774354575327210886748793653539500008360036264878845931095648985830230838878482809 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G011082P00AtanSeries.hi) = q11EdgeS005G011082P00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G011082P00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_0d8ee66c60fa2d78 : q11EdgeS005G011082P00AtanPositive.lo = N3.frac (866759718052509574854236060556769293844918965516411097498900746518107271579179064048680788927461454299206149857769172090627210075731397712746566588065795972109321603736275107) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G011082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bf2b0cc871d19f81 : q11EdgeS005G011082P00AtanPositive.hi = N3.frac (173351943610799946399036522576820663115095949988371060827551993141274692360048685229765445582774354575327210886748793653539500008360036264878845931095648985830230838878482809) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G011082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082P00AtanPositive_exact : atanP q11EdgeS005G011082P00AtanMagnitude = q11EdgeS005G011082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G011082P00AtanMagnitude q11EdgeS005G011082P00AtanReduced q11EdgeS005G011082P00AtanShifted q11EdgeS005G011082P00AtanPositive
    q11EdgeS005G011082P00AtanReduced_exact q11EdgeS005G011082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G011082P00AtanMagnitude = N3.frac (497232431753810878599) (850490831612500000000) := by simp only [q11EdgeS005G011082P00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (850490831612500000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (497232431753810878599 : Int) * 1 ≤ (1 : Int) * 850490831612500000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G011082P00AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G011082P00AtanShifted.lo = N3.frac (866759718052509574854236060556769293844918965516411097498900746518107271579179064048680788927461454299206149857769172090627210075731397712746566588065795972109321603736275107) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6071e5bbb3983097
  have hBridge10 : q11EdgeS005G011082P00AtanShifted.hi = N3.frac (173351943610799946399036522576820663115095949988371060827551993141274692360048685229765445582774354575327210886748793653539500008360036264878845931095648985830230838878482809) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_598a0b36d1e6e0b7
  have hBridge11 : q11EdgeS005G011082P00AtanPositive.lo = N3.frac (866759718052509574854236060556769293844918965516411097498900746518107271579179064048680788927461454299206149857769172090627210075731397712746566588065795972109321603736275107) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0d8ee66c60fa2d78
  have hBridge12 : q11EdgeS005G011082P00AtanPositive.hi = N3.frac (173351943610799946399036522576820663115095949988371060827551993141274692360048685229765445582774354575327210886748793653539500008360036264878845931095648985830230838878482809) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bf2b0cc871d19f81
  have hInt13 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt14 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt15 : (866759718052509574854236060556769293844918965516411097498900746518107271579179064048680788927461454299206149857769172090627210075731397712746566588065795972109321603736275107 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (866759718052509574854236060556769293844918965516411097498900746518107271579179064048680788927461454299206149857769172090627210075731397712746566588065795972109321603736275107 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G011082P00AtanShifted.lo = q11EdgeS005G011082P00AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt18 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt19 : (173351943610799946399036522576820663115095949988371060827551993141274692360048685229765445582774354575327210886748793653539500008360036264878845931095648985830230838878482809 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (173351943610799946399036522576820663115095949988371060827551993141274692360048685229765445582774354575327210886748793653539500008360036264878845931095648985830230838878482809 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G011082P00AtanShifted.hi = q11EdgeS005G011082P00AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G011082P00AtanValue_exact : atanI q11EdgeS005G011082P00AtanArgument = q11EdgeS005G011082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G011082P00AtanArgument q11EdgeS005G011082P00AtanMagnitude q11EdgeS005G011082P00AtanPositive q11EdgeS005G011082P00AtanValue
    q11EdgeS005G011082P00AtanMagnitude_exact q11EdgeS005G011082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G011082P00AtanArgument = N3.frac (497232431753810878599) (850490831612500000000) := by simp only [q11EdgeS005G011082P00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (850490831612500000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 850490831612500000000 ≤ (497232431753810878599 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G011082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G011082P00AtanPositive.lo = N3.frac (866759718052509574854236060556769293844918965516411097498900746518107271579179064048680788927461454299206149857769172090627210075731397712746566588065795972109321603736275107) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0d8ee66c60fa2d78
  have hBridge10 : q11EdgeS005G011082P00AtanPositive.hi = N3.frac (173351943610799946399036522576820663115095949988371060827551993141274692360048685229765445582774354575327210886748793653539500008360036264878845931095648985830230838878482809) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bf2b0cc871d19f81
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (581696743347 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (866759718052509574854236060556769293844918965516411097498900746518107271579179064048680788927461454299206149857769172090627210075731397712746566588065795972109321603736275107 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 502519619029006060266598712464922874922729566050962966820949315018820467496163404941897180665584206365774083232932994121094051378580963785452616904347756747154686316518572032 rfl
  have hInt13 : (866759718052509574854236060556769293844918965516411097498900746518107271579179064048680788927461454299206149857769172090627210075731397712746566588065795972109321603736275107 : Int) * 1099511627776 < ((581696743347 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1135812380223012945675002730797290500761699777993590960315438014713294497604376209777179500543530824288244702172910821419019185522634675437738311154134931252845313683481427967 rfl
  have hBridge14 : (rdn q11EdgeS005G011082P00AtanPositive.lo) = N3.frac (581696743347) 1099511627776 := root129_rdn_cert (581696743347 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((581696743349 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (173351943610799946399036522576820663115095949988371060827551993141274692360048685229765445582774354575327210886748793653539500008360036264878845931095648985830230838878482809 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 100526544692232213033437736127230813633977755073482981015898838887047111678143369628139484313831250116430900885493125188317778180079915439864132393888783645114619584822902783 rfl
  have hInt17 : (173351943610799946399036522576820663115095949988371060827551993141274692360048685229765445582774354575327210886748793653539500008360036264878845931095648985830230838878482809 : Int) * 1099511627776 ≤ (581696743349 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 227139855158171588154882552525211861502908113735427804411378627059375881341964553315675851927991756014372856195675637919704869200163212404774053217807753954885380415177097216 rfl
  have hBridge18 : (rup q11EdgeS005G011082P00AtanPositive.hi) = N3.frac (581696743349) 1099511627776 := root129_rup_cert (581696743349 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G011082P00AtanValue.lo = N3.frac (581696743347) (1099511627776) := by simp only [q11EdgeS005G011082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G011082P00AtanValue.hi = N3.frac (581696743349) (1099511627776) := by simp only [q11EdgeS005G011082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (581696743347 : Int) * 1099511627776 = (581696743347 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G011082P00AtanPositive.lo) = q11EdgeS005G011082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (581696743349 : Int) * 1099511627776 = (581696743349 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G011082P00AtanPositive.hi) = q11EdgeS005G011082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G011082P00 : EV := ⟨⟨((125091770597 : Rat) / 1099511627776), ((125091770601 : Rat) / 1099511627776)⟩, ⟨((588416943849 : Rat) / 2199023255552), ((588416943851 : Rat) / 2199023255552)⟩, ⟨((581696743347 : Rat) / 1099511627776), ((581696743349 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G011082P00AtU_exact : edge q11EdgeS005G011082P00U q11EdgeS005G011082Y = q11EdgeS005G011082P00 := by
  refine q11Edge082_exact q11EdgeS005G011082P00U q11EdgeS005G011082Y q11EdgeS005G011082P00LogArgument q11EdgeS005G011082P00AtanArgument q11EdgeS005G011082P00LogValue q11EdgeS005G011082P00AtanValue q11EdgeS005G011082P00
    q11EdgeS005G011082P00LogArgument_exact q11EdgeS005G011082P00AtanArgument_exact q11EdgeS005G011082P00LogValue_exact q11EdgeS005G011082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G011082P00U = N3.frac (497232431753810878599) (753885727751597005000) := by simp only [q11EdgeS005G011082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 753885727751597005000 ≤ (497232431753810878599 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G011082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (150777145550319401 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 150777145550319401 ≤ (170098166322500000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G011082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G011082P00LogValue.lo = N3.frac (588416943849) (1099511627776) := by simp only [q11EdgeS005G011082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G011082P00LogValue.hi = N3.frac (588416943851) (1099511627776) := by simp only [q11EdgeS005G011082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (588416943849 : Int) * (2199023255552 : Int) = (588416943849 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082P00LogValue.lo) = N3.frac (588416943849) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (588416943851 : Int) * (2199023255552 : Int) = (588416943851 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082P00LogValue.hi) = N3.frac (588416943851) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G011082P00AtanValue.lo = N3.frac (581696743347) (1099511627776) := by simp only [q11EdgeS005G011082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G011082P00AtanValue.hi = N3.frac (581696743349) (1099511627776) := by simp only [q11EdgeS005G011082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((588416943849 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1610606311703 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082P00LogValue.lo) - (1 : Rat)) = N3.frac (-1610606311703) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (753885727751597005000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1657812247354505599102232821760000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (497232431753810878599 : Int) * (-1610606311703 : Int) * (1657812247354505599102232821760000 : Int) = (-800845692966118998894933285944097 : Int) * 753885727751597005000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G011082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082P00LogValue.lo) - (1 : Rat))) = N3.frac (-800845692966118998894933285944097) (1657812247354505599102232821760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (150777145550319401 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (5180663272982829997194477568 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (170098166322500000 : Int) * (581696743347 : Int) * (5180663272982829997194477568 : Int) = (3092048418721706291606484375 : Int) * 150777145550319401 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G011082Y * q11EdgeS005G011082P00AtanValue.lo) = N3.frac (3092048418721706291606484375) (5180663272982829997194477568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1657812247354505599102232821760000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (5180663272982829997194477568 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (1657812247354505599102232821760000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-800845692966118998894933285944097 : Int) * 5180663272982829997194477568 + (3092048418721706291606484375 : Int) * 1657812247354505599102232821760000) * (1657812247354505599102232821760000 : Int) = (188609801024827014419141714055903 : Int) * 1657812247354505599102232821760000 * 5180663272982829997194477568 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G011082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G011082Y * q11EdgeS005G011082P00AtanValue.lo)) = N3.frac (188609801024827014419141714055903) (1657812247354505599102232821760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((588416943851 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1610606311701 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082P00LogValue.hi) - (1 : Rat)) = N3.frac (-1610606311701) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (753885727751597005000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (1657812247354505599102232821760000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (497232431753810878599 : Int) * (-1610606311701 : Int) * (1657812247354505599102232821760000 : Int) = (-800845692965124534031425664186899 : Int) * 753885727751597005000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G011082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082P00LogValue.hi) - (1 : Rat))) = N3.frac (-800845692965124534031425664186899) (1657812247354505599102232821760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (150777145550319401 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (5180663272982829997194477568 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (170098166322500000 : Int) * (581696743349 : Int) * (5180663272982829997194477568 : Int) = (3092048418732337427001640625 : Int) * 150777145550319401 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G011082Y * q11EdgeS005G011082P00AtanValue.hi) = N3.frac (3092048418732337427001640625) (5180663272982829997194477568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1657812247354505599102232821760000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (5180663272982829997194477568 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1657812247354505599102232821760000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-800845692965124534031425664186899 : Int) * 5180663272982829997194477568 + (3092048418732337427001640625 : Int) * 1657812247354505599102232821760000) * (1657812247354505599102232821760000 : Int) = (188609801029223442609099335813101 : Int) * 1657812247354505599102232821760000 * 5180663272982829997194477568 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G011082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G011082Y * q11EdgeS005G011082P00AtanValue.hi)) = N3.frac (188609801029223442609099335813101) (1657812247354505599102232821760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1657812247354505599102232821760000 : Nat) := by decide +kernel
  have hInt79 : (125091770597 : Int) * 1657812247354505599102232821760000 ≤ (188609801024827014419141714055903 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (188609801024827014419141714055903 : Int) * 1099511627776 < ((125091770597 : Int)+1) * 1657812247354505599102232821760000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G011082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G011082Y * q11EdgeS005G011082P00AtanValue.lo))) = N3.frac (125091770597) 1099511627776 := root129_rdn_cert (125091770597 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1657812247354505599102232821760000 : Nat) := by decide +kernel
  have hInt83 : ((125091770601 : Int)-1) * 1657812247354505599102232821760000 < (188609801029223442609099335813101 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (188609801029223442609099335813101 : Int) * 1099511627776 ≤ (125091770601 : Int) * 1657812247354505599102232821760000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G011082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G011082Y * q11EdgeS005G011082P00AtanValue.hi))) = N3.frac (125091770601) 1099511627776 := root129_rup_cert (125091770601 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G011082P00.g.lo = N3.frac (125091770597) (1099511627776) := by simp only [q11EdgeS005G011082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (125091770597 : Int) * 1099511627776 = (125091770597 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G011082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G011082Y * q11EdgeS005G011082P00AtanValue.lo))) = q11EdgeS005G011082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G011082P00.g.hi = N3.frac (125091770601) (1099511627776) := by simp only [q11EdgeS005G011082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (125091770601 : Int) * 1099511627776 = (125091770601 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G011082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G011082Y * q11EdgeS005G011082P00AtanValue.hi))) = q11EdgeS005G011082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G011082P00.l.lo = N3.frac (588416943849) (2199023255552) := by simp only [q11EdgeS005G011082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (588416943849 : Int) * 2199023255552 = (588416943849 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082P00LogValue.lo) = q11EdgeS005G011082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G011082P00.l.hi = N3.frac (588416943851) (2199023255552) := by simp only [q11EdgeS005G011082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (588416943851 : Int) * 2199023255552 = (588416943851 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082P00LogValue.hi) = q11EdgeS005G011082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G011082P00.a.lo = N3.frac (581696743347) (1099511627776) := by simp only [q11EdgeS005G011082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (581696743347 : Int) * 1099511627776 = (581696743347 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G011082P00AtanValue.lo = q11EdgeS005G011082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G011082P00.a.hi = N3.frac (581696743349) (1099511627776) := by simp only [q11EdgeS005G011082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (581696743349 : Int) * 1099511627776 = (581696743349 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G011082P00AtanValue.hi = q11EdgeS005G011082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G011082P00_exact : edge (q11EdgeS005G011082X - pinnedEdge 0) q11EdgeS005G011082Y = q11EdgeS005G011082P00 := by
  rw [q11EdgeS005G011082P00U_exact]
  exact q11EdgeS005G011082P00AtU_exact

end Li2Lean.P0.Q11Data
end
