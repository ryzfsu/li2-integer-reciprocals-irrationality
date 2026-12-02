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

def q11EdgeS005G011082P06U : Rat := ((-68181864059886875151 : Rat) / 753885727751597005000)
def q11EdgeS005G011082P06LogArgument : Rat := ((727983421243602722907603610743351461272801 : Rat) / 568343690507555038615793327924970025000000)
def q11EdgeS005G011082P06AtanArgument : Rat := ((-68181864059886875151 : Rat) / 850490831612500000000)
theorem q11EdgeS005G011082P06U_exact : q11EdgeS005G011082X - pinnedEdge 6 = q11EdgeS005G011082P06U := by
  have hBridge1 : q11EdgeS005G011082X = N3.frac (685703863691710129849) (753885727751597005000) := by simp only [q11EdgeS005G011082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (753885727751597005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (753885727751597005000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((685703863691710129849 : Int) * 32 - (32 : Int) * 753885727751597005000) * (753885727751597005000 : Int) = (-68181864059886875151 : Int) * 753885727751597005000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G011082X - pinnedEdge 6) = N3.frac (-68181864059886875151) (753885727751597005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G011082P06U = N3.frac (-68181864059886875151) (753885727751597005000) := by simp only [q11EdgeS005G011082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (753885727751597005000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (753885727751597005000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-68181864059886875151 : Int) * 753885727751597005000 = (-68181864059886875151 : Int) * 753885727751597005000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G011082X - pinnedEdge 6) = q11EdgeS005G011082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G011082P06LogArgument_exact : q11EdgeS005G011082P06U ^ 2 + q11EdgeS005G011082Y ^ 2 = q11EdgeS005G011082P06LogArgument := by
  have hBridge1 : q11EdgeS005G011082P06U = N3.frac (-68181864059886875151) (753885727751597005000) := by simp only [q11EdgeS005G011082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (753885727751597005000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (753885727751597005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (568343690507555038615793327924970025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-68181864059886875151 : Int) * (-68181864059886875151 : Int) * (568343690507555038615793327924970025000000 : Int) = (4648766586680893557447360743351461272801 : Int) * 753885727751597005000 * 753885727751597005000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G011082P06U * q11EdgeS005G011082P06U) = N3.frac (4648766586680893557447360743351461272801) (568343690507555038615793327924970025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082P06U ^ 2) = (q11EdgeS005G011082P06U * q11EdgeS005G011082P06U) := pow_two q11EdgeS005G011082P06U
  have hBridge8 : (q11EdgeS005G011082P06U ^ 2) = N3.frac (4648766586680893557447360743351461272801) (568343690507555038615793327924970025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((4648766586680893557447360743351461272801 : Int) * 22733747620302201544631733116998801 + (28933386186276873174006250000000000 : Int) * 568343690507555038615793327924970025000000) * (568343690507555038615793327924970025000000 : Int) = (727983421243602722907603610743351461272801 : Int) * 568343690507555038615793327924970025000000 * 22733747620302201544631733116998801 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G011082P06U ^ 2) + (q11EdgeS005G011082Y ^ 2)) = N3.frac (727983421243602722907603610743351461272801) (568343690507555038615793327924970025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G011082P06LogArgument = N3.frac (727983421243602722907603610743351461272801) (568343690507555038615793327924970025000000) := by simp only [q11EdgeS005G011082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (568343690507555038615793327924970025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (568343690507555038615793327924970025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (727983421243602722907603610743351461272801 : Int) * 568343690507555038615793327924970025000000 = (727983421243602722907603610743351461272801 : Int) * 568343690507555038615793327924970025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G011082P06U ^ 2) + (q11EdgeS005G011082Y ^ 2)) = q11EdgeS005G011082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G011082P06AtanArgument_exact : q11EdgeS005G011082P06U / q11EdgeS005G011082Y = q11EdgeS005G011082P06AtanArgument := by
  have hBridge1 : q11EdgeS005G011082P06U = N3.frac (-68181864059886875151) (753885727751597005000) := by simp only [q11EdgeS005G011082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G011082Y = N3.frac (170098166322500000) (150777145550319401) := by simp only [q11EdgeS005G011082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (753885727751597005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (150777145550319401 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (850490831612500000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (170098166322500000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-68181864059886875151 : Int) * 150777145550319401 * (850490831612500000000 : Int) = (-68181864059886875151 : Int) * 753885727751597005000 * (170098166322500000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G011082P06U / q11EdgeS005G011082Y) = N3.frac (-68181864059886875151) (850490831612500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G011082P06AtanArgument = N3.frac (-68181864059886875151) (850490831612500000000) := by simp only [q11EdgeS005G011082P06AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (850490831612500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (850490831612500000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-68181864059886875151 : Int) * 850490831612500000000 = (-68181864059886875151 : Int) * 850490831612500000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G011082P06U / q11EdgeS005G011082Y) = q11EdgeS005G011082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G011082P06LogK : Int := 0
def q11EdgeS005G011082P06LogDown : Rat := ((352087236057 : Rat) / 274877906944)
def q11EdgeS005G011082P06LogUp : Rat := ((1408348944229 : Rat) / 1099511627776)
def q11EdgeS005G011082P06LogY : Rat := ((77209329113 : Rat) / 626965143001)
theorem q11EdgeS005G011082P06LogK_exact : logRed q11EdgeS005G011082P06LogArgument = q11EdgeS005G011082P06LogK := by
  have hBridge1 : q11EdgeS005G011082P06LogArgument = N3.frac (727983421243602722907603610743351461272801) (568343690507555038615793327924970025000000) := by simp only [q11EdgeS005G011082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (568343690507555038615793327924970025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-178437019125570700108842914648860093432799 : Int) * 727983421243602722907603610743351461272801 + (228557462375517248950493872144981807271916 : Int) * 568343690507555038615793327924970025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G011082P06LogArgument.num = (727983421243602722907603610743351461272801 : Int) ∧ q11EdgeS005G011082P06LogArgument.den = (568343690507555038615793327924970025000000 : Nat) := N3.canonical hInt2 (-178437019125570700108842914648860093432799) (228557462375517248950493872144981807271916) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 139 ≤ 727983421243602722907603610743351461272801 := by decide +kernel
  have hInt6 : (727983421243602722907603610743351461272801 : Nat) < 2 ^ (139 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 727983421243602722907603610743351461272801 = 139 := N3.log2 hInt5 hInt6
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
  have hInt21 : (727983421243602722907603610743351461272801 : Int) * 1 * (1136687381015110077231586655849940050000000 : Int) = (727983421243602722907603610743351461272801 : Int) * 568343690507555038615793327924970025000000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G011082P06LogArgument / pow2z (1 : Int)) = N3.frac (727983421243602722907603610743351461272801) (1136687381015110077231586655849940050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (727983421243602722907603610743351461272801 : Int) * 3 ≤ (4 : Int) * 1136687381015110077231586655849940050000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G011082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (1136687381015110077231586655849940050000000 : Int) := by decide +kernel
  have hInt44 : 0 < (3 : Int) := by decide +kernel
  have hInt45 : (727983421243602722907603610743351461272801 : Int) * 3 < (2 : Int) * 1136687381015110077231586655849940050000000 := by decide +kernel
  have hBridge46 : (q11EdgeS005G011082P06LogArgument / pow2z (1 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (139 : Int) - 138 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G011082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G011082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 727983421243602722907603610743351461272801 : Int) - (Nat.log2 568343690507555038615793327924970025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS005G011082P06LogArgument 1 he hBridge42 hBridge46
theorem q11EdgeS005G011082P06LogDown_exact : rdn (q11EdgeS005G011082P06LogArgument / pow2z q11EdgeS005G011082P06LogK) = q11EdgeS005G011082P06LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G011082P06LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G011082P06LogK]
  have hBridge8 : pow2z q11EdgeS005G011082P06LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082P06LogArgument = N3.frac (727983421243602722907603610743351461272801) (568343690507555038615793327924970025000000) := by simp only [q11EdgeS005G011082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (568343690507555038615793327924970025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (568343690507555038615793327924970025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (727983421243602722907603610743351461272801 : Int) * 1 * (568343690507555038615793327924970025000000 : Int) = (727983421243602722907603610743351461272801 : Int) * 568343690507555038615793327924970025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G011082P06LogArgument / pow2z q11EdgeS005G011082P06LogK) = N3.frac (727983421243602722907603610743351461272801) (568343690507555038615793327924970025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (568343690507555038615793327924970025000000 : Nat) := by decide +kernel
  have hInt17 : (1408348944228 : Int) * 568343690507555038615793327924970025000000 ≤ (727983421243602722907603610743351461272801 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (727983421243602722907603610743351461272801 : Int) * 1099511627776 < ((1408348944228 : Int)+1) * 568343690507555038615793327924970025000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G011082P06LogArgument / pow2z q11EdgeS005G011082P06LogK)) = N3.frac (1408348944228) 1099511627776 := root129_rdn_cert (1408348944228 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G011082P06LogDown = N3.frac (352087236057) (274877906944) := by simp only [q11EdgeS005G011082P06LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1408348944228 : Int) * 274877906944 = (352087236057 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G011082P06LogArgument / pow2z q11EdgeS005G011082P06LogK)) = q11EdgeS005G011082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G011082P06LogUp_exact : rup (q11EdgeS005G011082P06LogArgument / pow2z q11EdgeS005G011082P06LogK) = q11EdgeS005G011082P06LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G011082P06LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G011082P06LogK]
  have hBridge8 : pow2z q11EdgeS005G011082P06LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082P06LogArgument = N3.frac (727983421243602722907603610743351461272801) (568343690507555038615793327924970025000000) := by simp only [q11EdgeS005G011082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (568343690507555038615793327924970025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (568343690507555038615793327924970025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (727983421243602722907603610743351461272801 : Int) * 1 * (568343690507555038615793327924970025000000 : Int) = (727983421243602722907603610743351461272801 : Int) * 568343690507555038615793327924970025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G011082P06LogArgument / pow2z q11EdgeS005G011082P06LogK) = N3.frac (727983421243602722907603610743351461272801) (568343690507555038615793327924970025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (568343690507555038615793327924970025000000 : Nat) := by decide +kernel
  have hInt17 : ((1408348944229 : Int)-1) * 568343690507555038615793327924970025000000 < (727983421243602722907603610743351461272801 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (727983421243602722907603610743351461272801 : Int) * 1099511627776 ≤ (1408348944229 : Int) * 568343690507555038615793327924970025000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G011082P06LogArgument / pow2z q11EdgeS005G011082P06LogK)) = N3.frac (1408348944229) 1099511627776 := root129_rup_cert (1408348944229 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G011082P06LogUp = N3.frac (1408348944229) (1099511627776) := by simp only [q11EdgeS005G011082P06LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1408348944229 : Int) * 1099511627776 = (1408348944229 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G011082P06LogArgument / pow2z q11EdgeS005G011082P06LogK)) = q11EdgeS005G011082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G011082P06LogY_exact : logCoordinate q11EdgeS005G011082P06LogDown = q11EdgeS005G011082P06LogY := by
  have hBridge1 : q11EdgeS005G011082P06LogDown = N3.frac (352087236057) (274877906944) := by simp only [q11EdgeS005G011082P06LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((352087236057 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (77209329113 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G011082P06LogDown - (1 : Rat)) = N3.frac (77209329113) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((352087236057 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (626965143001 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G011082P06LogDown + (1 : Rat)) = N3.frac (626965143001) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (626965143001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (626965143001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (77209329113 : Int) * 274877906944 * (626965143001 : Int) = (77209329113 : Int) * 274877906944 * (626965143001 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G011082P06LogDown - (1 : Rat)) / (q11EdgeS005G011082P06LogDown + (1 : Rat))) = N3.frac (77209329113) (626965143001) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G011082P06LogDown = ((q11EdgeS005G011082P06LogDown - (1 : Rat)) / (q11EdgeS005G011082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G011082P06LogDown = N3.frac (77209329113) (626965143001) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G011082P06LogY = N3.frac (77209329113) (626965143001) := by simp only [q11EdgeS005G011082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (626965143001 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (626965143001 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (77209329113 : Int) * 626965143001 = (77209329113 : Int) * 626965143001 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G011082P06LogDown = q11EdgeS005G011082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G011082P06LogH0 : Rat := ((4669271593257239536535062966299153612106442268098119881687955166809052446768333874410503996293321260326132145192897325044 : Rat) / 4645571641247927417977434691870589725210379157396619747943341626108707496450502851638098067774215805790843857028932850495)
def q11EdgeS005G011082P06LogH1 : Rat := ((3975647849659911589359277553020240685242802005552916725014152496786685375830758323119779763919621 : Rat) / 11818228137935653061581492884257368136842005648836360708773903493075699887609977159715645106280495)
def q11EdgeS005G011082P06LogH2 : Rat := ((6078974196128786182534979995889824643853283235592466415361612680056453024 : Rat) / 30065302422669064301535239101149419394813566577138120274150738970299710495)
def q11EdgeS005G011082P06LogH3 : Rat := ((15479760799843544411314786175402227487368452247055 : Rat) / 107079619626823341645616346302695692082198318396693)
def q11EdgeS005G011082P06LogH4 : Rat := ((4377589720439624116446932 : Rat) / 38915443763288173549314099)
def q11EdgeS005G011082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G011082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G011082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G011082P06LogP1 : Rat := ((5961280502079549366769 : Rat) / 393085290538264379286001)
def q11EdgeS005G011082P06LogP2 : Rat := ((35536865224473804182139300977829348881499361 : Rat) / 154516045637551719546343934058723942398554572001)
def q11EdgeS005G011082P06LogP3 : Rat := ((211845221767684477206315259730961317103172276466426074586828134609 : Rat) / 60737984692260735962697452729594786656189023388157818735658058525858001)
def q11EdgeS005G011082P06LogP4 : Rat := ((1262868789982415600902728264088398658442759752125450780092876659991595635134379443408321 : Rat) / 23875208359465965780972712897489632599680819492598708502573542410253939166888842746900293144001)
def q11EdgeS005G011082P06LogP5 : Rat := ((7528315094406967457077482011011276385150492109734153447242734393703847952904833475496480654802044606655484849 : Rat) / 9384993214642277612075625640142605505475513449286100500895639648704459588788894649773935490452961223819886579856430001)
def q11EdgeS005G011082P06LogP6 : Rat := ((44878397985799417053422094130289375098275606671220218350622280970011978334079396304206301334186759697367162389206049700678623582881 : Rat) / 3689102784477299488686011517077287302034516824664710772021340972501945070426701332445009754316197029908713950065501566038351875370753215716001)
theorem q11EdgeS005G011082P06LogH6_exact : hsum (q11EdgeS005G011082P06LogY ^ 2) 6 0 = q11EdgeS005G011082P06LogH6 := by
  have hBridge1 : q11EdgeS005G011082P06LogY = N3.frac (77209329113) (626965143001) := by simp only [q11EdgeS005G011082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (626965143001 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (626965143001 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (393085290538264379286001 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (77209329113 : Int) * (77209329113 : Int) * (393085290538264379286001 : Int) = (5961280502079549366769 : Int) * 626965143001 * 626965143001 := by decide +kernel
  have hBridge6 : (q11EdgeS005G011082P06LogY * q11EdgeS005G011082P06LogY) = N3.frac (5961280502079549366769) (393085290538264379286001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082P06LogY ^ 2) = (q11EdgeS005G011082P06LogY * q11EdgeS005G011082P06LogY) := pow_two q11EdgeS005G011082P06LogY
  have hBridge8 : (q11EdgeS005G011082P06LogY ^ 2) = N3.frac (5961280502079549366769) (393085290538264379286001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082P06LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G011082P06LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G011082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G011082P06LogH5_exact : hsum (q11EdgeS005G011082P06LogY ^ 2) 5 1 = q11EdgeS005G011082P06LogH5 := by
  have hBridge1 : q11EdgeS005G011082P06LogY = N3.frac (77209329113) (626965143001) := by simp only [q11EdgeS005G011082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (626965143001 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (626965143001 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (393085290538264379286001 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (77209329113 : Int) * (77209329113 : Int) * (393085290538264379286001 : Int) = (5961280502079549366769 : Int) * 626965143001 * 626965143001 := by decide +kernel
  have hBridge6 : (q11EdgeS005G011082P06LogY * q11EdgeS005G011082P06LogY) = N3.frac (5961280502079549366769) (393085290538264379286001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082P06LogY ^ 2) = (q11EdgeS005G011082P06LogY * q11EdgeS005G011082P06LogY) := pow_two q11EdgeS005G011082P06LogY
  have hBridge8 : (q11EdgeS005G011082P06LogY ^ 2) = N3.frac (5961280502079549366769) (393085290538264379286001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082P06LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G011082P06LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G011082P06LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G011082P06LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (393085290538264379286001 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5961280502079549366769 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 393085290538264379286001 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G011082P06LogY ^ 2) * q11EdgeS005G011082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G011082P06LogY ^ 2) * q11EdgeS005G011082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G011082P06LogY ^ 2) * q11EdgeS005G011082P06LogH6)) = q11EdgeS005G011082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G011082P06LogY ^ 2) 5 0 q11EdgeS005G011082P06LogH6 q11EdgeS005G011082P06LogH5 q11EdgeS005G011082P06LogH6_exact hBridge32
theorem q11EdgeS005G011082P06LogH4_exact : hsum (q11EdgeS005G011082P06LogY ^ 2) 4 2 = q11EdgeS005G011082P06LogH4 := by
  have hBridge1 : q11EdgeS005G011082P06LogY = N3.frac (77209329113) (626965143001) := by simp only [q11EdgeS005G011082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (626965143001 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (626965143001 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (393085290538264379286001 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (77209329113 : Int) * (77209329113 : Int) * (393085290538264379286001 : Int) = (5961280502079549366769 : Int) * 626965143001 * 626965143001 := by decide +kernel
  have hBridge6 : (q11EdgeS005G011082P06LogY * q11EdgeS005G011082P06LogY) = N3.frac (5961280502079549366769) (393085290538264379286001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082P06LogY ^ 2) = (q11EdgeS005G011082P06LogY * q11EdgeS005G011082P06LogY) := pow_two q11EdgeS005G011082P06LogY
  have hBridge8 : (q11EdgeS005G011082P06LogY ^ 2) = N3.frac (5961280502079549366769) (393085290538264379286001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082P06LogH4 = N3.frac (4377589720439624116446932) (38915443763288173549314099) := by simp only [q11EdgeS005G011082P06LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G011082P06LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G011082P06LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (393085290538264379286001 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4323938195920908172146011 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5961280502079549366769 : Int) * (1 : Int) * (4323938195920908172146011 : Int) = (5961280502079549366769 : Int) * 393085290538264379286001 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G011082P06LogY ^ 2) * q11EdgeS005G011082P06LogH5) = N3.frac (5961280502079549366769) (4323938195920908172146011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4323938195920908172146011 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (38915443763288173549314099 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 4323938195920908172146011 + (5961280502079549366769 : Int) * 9) * (38915443763288173549314099 : Int) = (4377589720439624116446932 : Int) * 9 * 4323938195920908172146011 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G011082P06LogY ^ 2) * q11EdgeS005G011082P06LogH5)) = N3.frac (4377589720439624116446932) (38915443763288173549314099) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (38915443763288173549314099 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (38915443763288173549314099 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (4377589720439624116446932 : Int) * 38915443763288173549314099 = (4377589720439624116446932 : Int) * 38915443763288173549314099 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G011082P06LogY ^ 2) * q11EdgeS005G011082P06LogH5)) = q11EdgeS005G011082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G011082P06LogY ^ 2) 4 1 q11EdgeS005G011082P06LogH5 q11EdgeS005G011082P06LogH4 q11EdgeS005G011082P06LogH5_exact hBridge32
theorem q11EdgeS005G011082P06LogH3_exact : hsum (q11EdgeS005G011082P06LogY ^ 2) 3 3 = q11EdgeS005G011082P06LogH3 := by
  have hBridge1 : q11EdgeS005G011082P06LogY = N3.frac (77209329113) (626965143001) := by simp only [q11EdgeS005G011082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (626965143001 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (626965143001 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (393085290538264379286001 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (77209329113 : Int) * (77209329113 : Int) * (393085290538264379286001 : Int) = (5961280502079549366769 : Int) * 626965143001 * 626965143001 := by decide +kernel
  have hBridge6 : (q11EdgeS005G011082P06LogY * q11EdgeS005G011082P06LogY) = N3.frac (5961280502079549366769) (393085290538264379286001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082P06LogY ^ 2) = (q11EdgeS005G011082P06LogY * q11EdgeS005G011082P06LogY) := pow_two q11EdgeS005G011082P06LogY
  have hBridge8 : (q11EdgeS005G011082P06LogY ^ 2) = N3.frac (5961280502079549366769) (393085290538264379286001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082P06LogH3 = N3.frac (15479760799843544411314786175402227487368452247055) (107079619626823341645616346302695692082198318396693) := by simp only [q11EdgeS005G011082P06LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G011082P06LogH4 = N3.frac (4377589720439624116446932) (38915443763288173549314099) := by simp only [q11EdgeS005G011082P06LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (393085290538264379286001 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (38915443763288173549314099 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (15297088518117620235088049471813670297456902628099 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5961280502079549366769 : Int) * (4377589720439624116446932 : Int) * (15297088518117620235088049471813670297456902628099 : Int) = (26096040246560596603819529084079598558792802708 : Int) * 393085290538264379286001 * 38915443763288173549314099 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G011082P06LogY ^ 2) * q11EdgeS005G011082P06LogH4) = N3.frac (26096040246560596603819529084079598558792802708) (15297088518117620235088049471813670297456902628099) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (15297088518117620235088049471813670297456902628099 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (107079619626823341645616346302695692082198318396693 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 15297088518117620235088049471813670297456902628099 + (26096040246560596603819529084079598558792802708 : Int) * 7) * (107079619626823341645616346302695692082198318396693 : Int) = (15479760799843544411314786175402227487368452247055 : Int) * 7 * 15297088518117620235088049471813670297456902628099 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G011082P06LogY ^ 2) * q11EdgeS005G011082P06LogH4)) = N3.frac (15479760799843544411314786175402227487368452247055) (107079619626823341645616346302695692082198318396693) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (107079619626823341645616346302695692082198318396693 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (107079619626823341645616346302695692082198318396693 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (15479760799843544411314786175402227487368452247055 : Int) * 107079619626823341645616346302695692082198318396693 = (15479760799843544411314786175402227487368452247055 : Int) * 107079619626823341645616346302695692082198318396693 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G011082P06LogY ^ 2) * q11EdgeS005G011082P06LogH4)) = q11EdgeS005G011082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G011082P06LogY ^ 2) 3 2 q11EdgeS005G011082P06LogH4 q11EdgeS005G011082P06LogH3 q11EdgeS005G011082P06LogH4_exact hBridge32
theorem q11EdgeS005G011082P06LogH2_exact : hsum (q11EdgeS005G011082P06LogY ^ 2) 2 4 = q11EdgeS005G011082P06LogH2 := by
  have hBridge1 : q11EdgeS005G011082P06LogY = N3.frac (77209329113) (626965143001) := by simp only [q11EdgeS005G011082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (626965143001 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (626965143001 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (393085290538264379286001 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (77209329113 : Int) * (77209329113 : Int) * (393085290538264379286001 : Int) = (5961280502079549366769 : Int) * 626965143001 * 626965143001 := by decide +kernel
  have hBridge6 : (q11EdgeS005G011082P06LogY * q11EdgeS005G011082P06LogY) = N3.frac (5961280502079549366769) (393085290538264379286001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082P06LogY ^ 2) = (q11EdgeS005G011082P06LogY * q11EdgeS005G011082P06LogY) := pow_two q11EdgeS005G011082P06LogY
  have hBridge8 : (q11EdgeS005G011082P06LogY ^ 2) = N3.frac (5961280502079549366769) (393085290538264379286001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082P06LogH2 = N3.frac (6078974196128786182534979995889824643853283235592466415361612680056453024) (30065302422669064301535239101149419394813566577138120274150738970299710495) := by simp only [q11EdgeS005G011082P06LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G011082P06LogH3 = N3.frac (15479760799843544411314786175402227487368452247055) (107079619626823341645616346302695692082198318396693) := by simp only [q11EdgeS005G011082P06LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (393085290538264379286001 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (107079619626823341645616346302695692082198318396693 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (6013060484533812860307047820229883878962713315427624054830147794059942099 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5961280502079549366769 : Int) * (15479760799843544411314786175402227487368452247055 : Int) * (6013060484533812860307047820229883878962713315427624054830147794059942099 : Int) = (13182742318994664445586435131988152978113984032968472106292977199302185 : Int) * 393085290538264379286001 * 107079619626823341645616346302695692082198318396693 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G011082P06LogY ^ 2) * q11EdgeS005G011082P06LogH3) = N3.frac (13182742318994664445586435131988152978113984032968472106292977199302185) (6013060484533812860307047820229883878962713315427624054830147794059942099) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (6013060484533812860307047820229883878962713315427624054830147794059942099 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (30065302422669064301535239101149419394813566577138120274150738970299710495 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 6013060484533812860307047820229883878962713315427624054830147794059942099 + (13182742318994664445586435131988152978113984032968472106292977199302185 : Int) * 5) * (30065302422669064301535239101149419394813566577138120274150738970299710495 : Int) = (6078974196128786182534979995889824643853283235592466415361612680056453024 : Int) * 5 * 6013060484533812860307047820229883878962713315427624054830147794059942099 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G011082P06LogY ^ 2) * q11EdgeS005G011082P06LogH3)) = N3.frac (6078974196128786182534979995889824643853283235592466415361612680056453024) (30065302422669064301535239101149419394813566577138120274150738970299710495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (30065302422669064301535239101149419394813566577138120274150738970299710495 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (30065302422669064301535239101149419394813566577138120274150738970299710495 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (6078974196128786182534979995889824643853283235592466415361612680056453024 : Int) * 30065302422669064301535239101149419394813566577138120274150738970299710495 = (6078974196128786182534979995889824643853283235592466415361612680056453024 : Int) * 30065302422669064301535239101149419394813566577138120274150738970299710495 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G011082P06LogY ^ 2) * q11EdgeS005G011082P06LogH3)) = q11EdgeS005G011082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G011082P06LogY ^ 2) 2 3 q11EdgeS005G011082P06LogH3 q11EdgeS005G011082P06LogH2 q11EdgeS005G011082P06LogH3_exact hBridge32
theorem q11EdgeS005G011082P06LogH1_exact : hsum (q11EdgeS005G011082P06LogY ^ 2) 1 5 = q11EdgeS005G011082P06LogH1 := by
  have hBridge1 : q11EdgeS005G011082P06LogY = N3.frac (77209329113) (626965143001) := by simp only [q11EdgeS005G011082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (626965143001 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (626965143001 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (393085290538264379286001 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (77209329113 : Int) * (77209329113 : Int) * (393085290538264379286001 : Int) = (5961280502079549366769 : Int) * 626965143001 * 626965143001 := by decide +kernel
  have hBridge6 : (q11EdgeS005G011082P06LogY * q11EdgeS005G011082P06LogY) = N3.frac (5961280502079549366769) (393085290538264379286001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082P06LogY ^ 2) = (q11EdgeS005G011082P06LogY * q11EdgeS005G011082P06LogY) := pow_two q11EdgeS005G011082P06LogY
  have hBridge8 : (q11EdgeS005G011082P06LogY ^ 2) = N3.frac (5961280502079549366769) (393085290538264379286001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082P06LogH1 = N3.frac (3975647849659911589359277553020240685242802005552916725014152496786685375830758323119779763919621) (11818228137935653061581492884257368136842005648836360708773903493075699887609977159715645106280495) := by simp only [q11EdgeS005G011082P06LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G011082P06LogH2 = N3.frac (6078974196128786182534979995889824643853283235592466415361612680056453024) (30065302422669064301535239101149419394813566577138120274150738970299710495) := by simp only [q11EdgeS005G011082P06LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (393085290538264379286001 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (30065302422669064301535239101149419394813566577138120274150738970299710495 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (11818228137935653061581492884257368136842005648836360708773903493075699887609977159715645106280495 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5961280502079549366769 : Int) * (6078974196128786182534979995889824643853283235592466415361612680056453024 : Int) * (11818228137935653061581492884257368136842005648836360708773903493075699887609977159715645106280495 : Int) = (36238470348027235498779924934451306295466789274129822089517999094785413294099269881231395159456 : Int) * 393085290538264379286001 * 30065302422669064301535239101149419394813566577138120274150738970299710495 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G011082P06LogY ^ 2) * q11EdgeS005G011082P06LogH2) = N3.frac (36238470348027235498779924934451306295466789274129822089517999094785413294099269881231395159456) (11818228137935653061581492884257368136842005648836360708773903493075699887609977159715645106280495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (11818228137935653061581492884257368136842005648836360708773903493075699887609977159715645106280495 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11818228137935653061581492884257368136842005648836360708773903493075699887609977159715645106280495 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 11818228137935653061581492884257368136842005648836360708773903493075699887609977159715645106280495 + (36238470348027235498779924934451306295466789274129822089517999094785413294099269881231395159456 : Int) * 3) * (11818228137935653061581492884257368136842005648836360708773903493075699887609977159715645106280495 : Int) = (3975647849659911589359277553020240685242802005552916725014152496786685375830758323119779763919621 : Int) * 3 * 11818228137935653061581492884257368136842005648836360708773903493075699887609977159715645106280495 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G011082P06LogY ^ 2) * q11EdgeS005G011082P06LogH2)) = N3.frac (3975647849659911589359277553020240685242802005552916725014152496786685375830758323119779763919621) (11818228137935653061581492884257368136842005648836360708773903493075699887609977159715645106280495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11818228137935653061581492884257368136842005648836360708773903493075699887609977159715645106280495 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11818228137935653061581492884257368136842005648836360708773903493075699887609977159715645106280495 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3975647849659911589359277553020240685242802005552916725014152496786685375830758323119779763919621 : Int) * 11818228137935653061581492884257368136842005648836360708773903493075699887609977159715645106280495 = (3975647849659911589359277553020240685242802005552916725014152496786685375830758323119779763919621 : Int) * 11818228137935653061581492884257368136842005648836360708773903493075699887609977159715645106280495 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G011082P06LogY ^ 2) * q11EdgeS005G011082P06LogH2)) = q11EdgeS005G011082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G011082P06LogY ^ 2) 1 4 q11EdgeS005G011082P06LogH2 q11EdgeS005G011082P06LogH1 q11EdgeS005G011082P06LogH2_exact hBridge32
theorem q11EdgeS005G011082P06LogH0_exact : hsum (q11EdgeS005G011082P06LogY ^ 2) 0 6 = q11EdgeS005G011082P06LogH0 := by
  have hBridge1 : q11EdgeS005G011082P06LogY = N3.frac (77209329113) (626965143001) := by simp only [q11EdgeS005G011082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (626965143001 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (626965143001 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (393085290538264379286001 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (77209329113 : Int) * (77209329113 : Int) * (393085290538264379286001 : Int) = (5961280502079549366769 : Int) * 626965143001 * 626965143001 := by decide +kernel
  have hBridge6 : (q11EdgeS005G011082P06LogY * q11EdgeS005G011082P06LogY) = N3.frac (5961280502079549366769) (393085290538264379286001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082P06LogY ^ 2) = (q11EdgeS005G011082P06LogY * q11EdgeS005G011082P06LogY) := pow_two q11EdgeS005G011082P06LogY
  have hBridge8 : (q11EdgeS005G011082P06LogY ^ 2) = N3.frac (5961280502079549366769) (393085290538264379286001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082P06LogH0 = N3.frac (4669271593257239536535062966299153612106442268098119881687955166809052446768333874410503996293321260326132145192897325044) (4645571641247927417977434691870589725210379157396619747943341626108707496450502851638098067774215805790843857028932850495) := by simp only [q11EdgeS005G011082P06LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G011082P06LogH1 = N3.frac (3975647849659911589359277553020240685242802005552916725014152496786685375830758323119779763919621) (11818228137935653061581492884257368136842005648836360708773903493075699887609977159715645106280495) := by simp only [q11EdgeS005G011082P06LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (393085290538264379286001 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11818228137935653061581492884257368136842005648836360708773903493075699887609977159715645106280495 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4645571641247927417977434691870589725210379157396619747943341626108707496450502851638098067774215805790843857028932850495 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5961280502079549366769 : Int) * (3975647849659911589359277553020240685242802005552916725014152496786685375830758323119779763919621 : Int) * (4645571641247927417977434691870589725210379157396619747943341626108707496450502851638098067774215805790843857028932850495 : Int) = (23699952009312118557628274428563886896063110701500133744613540700344950317831022772405928519105454535288288163964474549 : Int) * 393085290538264379286001 * 11818228137935653061581492884257368136842005648836360708773903493075699887609977159715645106280495 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G011082P06LogY ^ 2) * q11EdgeS005G011082P06LogH1) = N3.frac (23699952009312118557628274428563886896063110701500133744613540700344950317831022772405928519105454535288288163964474549) (4645571641247927417977434691870589725210379157396619747943341626108707496450502851638098067774215805790843857028932850495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4645571641247927417977434691870589725210379157396619747943341626108707496450502851638098067774215805790843857028932850495 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (4645571641247927417977434691870589725210379157396619747943341626108707496450502851638098067774215805790843857028932850495 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 4645571641247927417977434691870589725210379157396619747943341626108707496450502851638098067774215805790843857028932850495 + (23699952009312118557628274428563886896063110701500133744613540700344950317831022772405928519105454535288288163964474549 : Int) * 1) * (4645571641247927417977434691870589725210379157396619747943341626108707496450502851638098067774215805790843857028932850495 : Int) = (4669271593257239536535062966299153612106442268098119881687955166809052446768333874410503996293321260326132145192897325044 : Int) * 1 * 4645571641247927417977434691870589725210379157396619747943341626108707496450502851638098067774215805790843857028932850495 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G011082P06LogY ^ 2) * q11EdgeS005G011082P06LogH1)) = N3.frac (4669271593257239536535062966299153612106442268098119881687955166809052446768333874410503996293321260326132145192897325044) (4645571641247927417977434691870589725210379157396619747943341626108707496450502851638098067774215805790843857028932850495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4645571641247927417977434691870589725210379157396619747943341626108707496450502851638098067774215805790843857028932850495 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4645571641247927417977434691870589725210379157396619747943341626108707496450502851638098067774215805790843857028932850495 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (4669271593257239536535062966299153612106442268098119881687955166809052446768333874410503996293321260326132145192897325044 : Int) * 4645571641247927417977434691870589725210379157396619747943341626108707496450502851638098067774215805790843857028932850495 = (4669271593257239536535062966299153612106442268098119881687955166809052446768333874410503996293321260326132145192897325044 : Int) * 4645571641247927417977434691870589725210379157396619747943341626108707496450502851638098067774215805790843857028932850495 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G011082P06LogY ^ 2) * q11EdgeS005G011082P06LogH1)) = q11EdgeS005G011082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G011082P06LogY ^ 2) 0 5 q11EdgeS005G011082P06LogH1 q11EdgeS005G011082P06LogH0 q11EdgeS005G011082P06LogH1_exact hBridge32
theorem q11EdgeS005G011082P06LogP0_exact : (q11EdgeS005G011082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G011082P06LogP0 := by
  have hBridge1 : q11EdgeS005G011082P06LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G011082P06LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G011082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G011082P06LogP1_exact : (q11EdgeS005G011082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G011082P06LogP1 := by
  have hBridge1 : q11EdgeS005G011082P06LogP1 = N3.frac (5961280502079549366769) (393085290538264379286001) := by simp only [q11EdgeS005G011082P06LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G011082P06LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G011082P06LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G011082P06LogY = N3.frac (77209329113) (626965143001) := by simp only [q11EdgeS005G011082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (626965143001 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (626965143001 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (393085290538264379286001 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (77209329113 : Int) * (77209329113 : Int) * (393085290538264379286001 : Int) = (5961280502079549366769 : Int) * 626965143001 * 626965143001 := by decide +kernel
  have hBridge8 : (q11EdgeS005G011082P06LogY * q11EdgeS005G011082P06LogY) = N3.frac (5961280502079549366769) (393085290538264379286001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082P06LogY ^ 2) = (q11EdgeS005G011082P06LogY * q11EdgeS005G011082P06LogY) := pow_two q11EdgeS005G011082P06LogY
  have hBridge10 : (q11EdgeS005G011082P06LogY ^ 2) = N3.frac (5961280502079549366769) (393085290538264379286001) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (393085290538264379286001 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (393085290538264379286001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (5961280502079549366769 : Int) * (393085290538264379286001 : Int) = (5961280502079549366769 : Int) * 1 * 393085290538264379286001 := by decide +kernel
  have hBridge15 : (q11EdgeS005G011082P06LogP0 * (q11EdgeS005G011082P06LogY ^ 2)) = N3.frac (5961280502079549366769) (393085290538264379286001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (393085290538264379286001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (393085290538264379286001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5961280502079549366769 : Int) * 393085290538264379286001 = (5961280502079549366769 : Int) * 393085290538264379286001 := by decide +kernel
  have hBridge19 : (q11EdgeS005G011082P06LogP0 * (q11EdgeS005G011082P06LogY ^ 2)) = q11EdgeS005G011082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082P06LogY ^ 2) 0 q11EdgeS005G011082P06LogP0 q11EdgeS005G011082P06LogP1 q11EdgeS005G011082P06LogP0_exact hBridge19
theorem q11EdgeS005G011082P06LogP2_exact : (q11EdgeS005G011082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G011082P06LogP2 := by
  have hBridge1 : q11EdgeS005G011082P06LogP2 = N3.frac (35536865224473804182139300977829348881499361) (154516045637551719546343934058723942398554572001) := by simp only [q11EdgeS005G011082P06LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G011082P06LogP1 = N3.frac (5961280502079549366769) (393085290538264379286001) := by simp only [q11EdgeS005G011082P06LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G011082P06LogY = N3.frac (77209329113) (626965143001) := by simp only [q11EdgeS005G011082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (626965143001 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (626965143001 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (393085290538264379286001 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (77209329113 : Int) * (77209329113 : Int) * (393085290538264379286001 : Int) = (5961280502079549366769 : Int) * 626965143001 * 626965143001 := by decide +kernel
  have hBridge8 : (q11EdgeS005G011082P06LogY * q11EdgeS005G011082P06LogY) = N3.frac (5961280502079549366769) (393085290538264379286001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082P06LogY ^ 2) = (q11EdgeS005G011082P06LogY * q11EdgeS005G011082P06LogY) := pow_two q11EdgeS005G011082P06LogY
  have hBridge10 : (q11EdgeS005G011082P06LogY ^ 2) = N3.frac (5961280502079549366769) (393085290538264379286001) := hBridge9.trans hBridge8
  have hInt11 : (393085290538264379286001 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (393085290538264379286001 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (154516045637551719546343934058723942398554572001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5961280502079549366769 : Int) * (5961280502079549366769 : Int) * (154516045637551719546343934058723942398554572001 : Int) = (35536865224473804182139300977829348881499361 : Int) * 393085290538264379286001 * 393085290538264379286001 := by decide +kernel
  have hBridge15 : (q11EdgeS005G011082P06LogP1 * (q11EdgeS005G011082P06LogY ^ 2)) = N3.frac (35536865224473804182139300977829348881499361) (154516045637551719546343934058723942398554572001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (154516045637551719546343934058723942398554572001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (154516045637551719546343934058723942398554572001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (35536865224473804182139300977829348881499361 : Int) * 154516045637551719546343934058723942398554572001 = (35536865224473804182139300977829348881499361 : Int) * 154516045637551719546343934058723942398554572001 := by decide +kernel
  have hBridge19 : (q11EdgeS005G011082P06LogP1 * (q11EdgeS005G011082P06LogY ^ 2)) = q11EdgeS005G011082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082P06LogY ^ 2) 1 q11EdgeS005G011082P06LogP1 q11EdgeS005G011082P06LogP2 q11EdgeS005G011082P06LogP1_exact hBridge19
theorem q11EdgeS005G011082P06LogP3_exact : (q11EdgeS005G011082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G011082P06LogP3 := by
  have hBridge1 : q11EdgeS005G011082P06LogP3 = N3.frac (211845221767684477206315259730961317103172276466426074586828134609) (60737984692260735962697452729594786656189023388157818735658058525858001) := by simp only [q11EdgeS005G011082P06LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G011082P06LogP2 = N3.frac (35536865224473804182139300977829348881499361) (154516045637551719546343934058723942398554572001) := by simp only [q11EdgeS005G011082P06LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G011082P06LogY = N3.frac (77209329113) (626965143001) := by simp only [q11EdgeS005G011082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (626965143001 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (626965143001 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (393085290538264379286001 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (77209329113 : Int) * (77209329113 : Int) * (393085290538264379286001 : Int) = (5961280502079549366769 : Int) * 626965143001 * 626965143001 := by decide +kernel
  have hBridge8 : (q11EdgeS005G011082P06LogY * q11EdgeS005G011082P06LogY) = N3.frac (5961280502079549366769) (393085290538264379286001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082P06LogY ^ 2) = (q11EdgeS005G011082P06LogY * q11EdgeS005G011082P06LogY) := pow_two q11EdgeS005G011082P06LogY
  have hBridge10 : (q11EdgeS005G011082P06LogY ^ 2) = N3.frac (5961280502079549366769) (393085290538264379286001) := hBridge9.trans hBridge8
  have hInt11 : (154516045637551719546343934058723942398554572001 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (393085290538264379286001 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (60737984692260735962697452729594786656189023388157818735658058525858001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (35536865224473804182139300977829348881499361 : Int) * (5961280502079549366769 : Int) * (60737984692260735962697452729594786656189023388157818735658058525858001 : Int) = (211845221767684477206315259730961317103172276466426074586828134609 : Int) * 154516045637551719546343934058723942398554572001 * 393085290538264379286001 := by decide +kernel
  have hBridge15 : (q11EdgeS005G011082P06LogP2 * (q11EdgeS005G011082P06LogY ^ 2)) = N3.frac (211845221767684477206315259730961317103172276466426074586828134609) (60737984692260735962697452729594786656189023388157818735658058525858001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (60737984692260735962697452729594786656189023388157818735658058525858001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (60737984692260735962697452729594786656189023388157818735658058525858001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (211845221767684477206315259730961317103172276466426074586828134609 : Int) * 60737984692260735962697452729594786656189023388157818735658058525858001 = (211845221767684477206315259730961317103172276466426074586828134609 : Int) * 60737984692260735962697452729594786656189023388157818735658058525858001 := by decide +kernel
  have hBridge19 : (q11EdgeS005G011082P06LogP2 * (q11EdgeS005G011082P06LogY ^ 2)) = q11EdgeS005G011082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082P06LogY ^ 2) 2 q11EdgeS005G011082P06LogP2 q11EdgeS005G011082P06LogP3 q11EdgeS005G011082P06LogP2_exact hBridge19
theorem q11EdgeS005G011082P06LogP4_exact : (q11EdgeS005G011082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G011082P06LogP4 := by
  have hBridge1 : q11EdgeS005G011082P06LogP4 = N3.frac (1262868789982415600902728264088398658442759752125450780092876659991595635134379443408321) (23875208359465965780972712897489632599680819492598708502573542410253939166888842746900293144001) := by simp only [q11EdgeS005G011082P06LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G011082P06LogP3 = N3.frac (211845221767684477206315259730961317103172276466426074586828134609) (60737984692260735962697452729594786656189023388157818735658058525858001) := by simp only [q11EdgeS005G011082P06LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G011082P06LogY = N3.frac (77209329113) (626965143001) := by simp only [q11EdgeS005G011082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (626965143001 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (626965143001 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (393085290538264379286001 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (77209329113 : Int) * (77209329113 : Int) * (393085290538264379286001 : Int) = (5961280502079549366769 : Int) * 626965143001 * 626965143001 := by decide +kernel
  have hBridge8 : (q11EdgeS005G011082P06LogY * q11EdgeS005G011082P06LogY) = N3.frac (5961280502079549366769) (393085290538264379286001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082P06LogY ^ 2) = (q11EdgeS005G011082P06LogY * q11EdgeS005G011082P06LogY) := pow_two q11EdgeS005G011082P06LogY
  have hBridge10 : (q11EdgeS005G011082P06LogY ^ 2) = N3.frac (5961280502079549366769) (393085290538264379286001) := hBridge9.trans hBridge8
  have hInt11 : (60737984692260735962697452729594786656189023388157818735658058525858001 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (393085290538264379286001 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (23875208359465965780972712897489632599680819492598708502573542410253939166888842746900293144001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (211845221767684477206315259730961317103172276466426074586828134609 : Int) * (5961280502079549366769 : Int) * (23875208359465965780972712897489632599680819492598708502573542410253939166888842746900293144001 : Int) = (1262868789982415600902728264088398658442759752125450780092876659991595635134379443408321 : Int) * 60737984692260735962697452729594786656189023388157818735658058525858001 * 393085290538264379286001 := by decide +kernel
  have hBridge15 : (q11EdgeS005G011082P06LogP3 * (q11EdgeS005G011082P06LogY ^ 2)) = N3.frac (1262868789982415600902728264088398658442759752125450780092876659991595635134379443408321) (23875208359465965780972712897489632599680819492598708502573542410253939166888842746900293144001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (23875208359465965780972712897489632599680819492598708502573542410253939166888842746900293144001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (23875208359465965780972712897489632599680819492598708502573542410253939166888842746900293144001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1262868789982415600902728264088398658442759752125450780092876659991595635134379443408321 : Int) * 23875208359465965780972712897489632599680819492598708502573542410253939166888842746900293144001 = (1262868789982415600902728264088398658442759752125450780092876659991595635134379443408321 : Int) * 23875208359465965780972712897489632599680819492598708502573542410253939166888842746900293144001 := by decide +kernel
  have hBridge19 : (q11EdgeS005G011082P06LogP3 * (q11EdgeS005G011082P06LogY ^ 2)) = q11EdgeS005G011082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082P06LogY ^ 2) 3 q11EdgeS005G011082P06LogP3 q11EdgeS005G011082P06LogP4 q11EdgeS005G011082P06LogP3_exact hBridge19
theorem q11EdgeS005G011082P06LogP5_exact : (q11EdgeS005G011082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G011082P06LogP5 := by
  have hBridge1 : q11EdgeS005G011082P06LogP5 = N3.frac (7528315094406967457077482011011276385150492109734153447242734393703847952904833475496480654802044606655484849) (9384993214642277612075625640142605505475513449286100500895639648704459588788894649773935490452961223819886579856430001) := by simp only [q11EdgeS005G011082P06LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G011082P06LogP4 = N3.frac (1262868789982415600902728264088398658442759752125450780092876659991595635134379443408321) (23875208359465965780972712897489632599680819492598708502573542410253939166888842746900293144001) := by simp only [q11EdgeS005G011082P06LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G011082P06LogY = N3.frac (77209329113) (626965143001) := by simp only [q11EdgeS005G011082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (626965143001 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (626965143001 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (393085290538264379286001 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (77209329113 : Int) * (77209329113 : Int) * (393085290538264379286001 : Int) = (5961280502079549366769 : Int) * 626965143001 * 626965143001 := by decide +kernel
  have hBridge8 : (q11EdgeS005G011082P06LogY * q11EdgeS005G011082P06LogY) = N3.frac (5961280502079549366769) (393085290538264379286001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082P06LogY ^ 2) = (q11EdgeS005G011082P06LogY * q11EdgeS005G011082P06LogY) := pow_two q11EdgeS005G011082P06LogY
  have hBridge10 : (q11EdgeS005G011082P06LogY ^ 2) = N3.frac (5961280502079549366769) (393085290538264379286001) := hBridge9.trans hBridge8
  have hInt11 : (23875208359465965780972712897489632599680819492598708502573542410253939166888842746900293144001 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (393085290538264379286001 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (9384993214642277612075625640142605505475513449286100500895639648704459588788894649773935490452961223819886579856430001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1262868789982415600902728264088398658442759752125450780092876659991595635134379443408321 : Int) * (5961280502079549366769 : Int) * (9384993214642277612075625640142605505475513449286100500895639648704459588788894649773935490452961223819886579856430001 : Int) = (7528315094406967457077482011011276385150492109734153447242734393703847952904833475496480654802044606655484849 : Int) * 23875208359465965780972712897489632599680819492598708502573542410253939166888842746900293144001 * 393085290538264379286001 := by decide +kernel
  have hBridge15 : (q11EdgeS005G011082P06LogP4 * (q11EdgeS005G011082P06LogY ^ 2)) = N3.frac (7528315094406967457077482011011276385150492109734153447242734393703847952904833475496480654802044606655484849) (9384993214642277612075625640142605505475513449286100500895639648704459588788894649773935490452961223819886579856430001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9384993214642277612075625640142605505475513449286100500895639648704459588788894649773935490452961223819886579856430001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (9384993214642277612075625640142605505475513449286100500895639648704459588788894649773935490452961223819886579856430001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (7528315094406967457077482011011276385150492109734153447242734393703847952904833475496480654802044606655484849 : Int) * 9384993214642277612075625640142605505475513449286100500895639648704459588788894649773935490452961223819886579856430001 = (7528315094406967457077482011011276385150492109734153447242734393703847952904833475496480654802044606655484849 : Int) * 9384993214642277612075625640142605505475513449286100500895639648704459588788894649773935490452961223819886579856430001 := by decide +kernel
  have hBridge19 : (q11EdgeS005G011082P06LogP4 * (q11EdgeS005G011082P06LogY ^ 2)) = q11EdgeS005G011082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082P06LogY ^ 2) 4 q11EdgeS005G011082P06LogP4 q11EdgeS005G011082P06LogP5 q11EdgeS005G011082P06LogP4_exact hBridge19
theorem q11EdgeS005G011082P06LogP6_exact : (q11EdgeS005G011082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G011082P06LogP6 := by
  have hBridge1 : q11EdgeS005G011082P06LogP6 = N3.frac (44878397985799417053422094130289375098275606671220218350622280970011978334079396304206301334186759697367162389206049700678623582881) (3689102784477299488686011517077287302034516824664710772021340972501945070426701332445009754316197029908713950065501566038351875370753215716001) := by simp only [q11EdgeS005G011082P06LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G011082P06LogP5 = N3.frac (7528315094406967457077482011011276385150492109734153447242734393703847952904833475496480654802044606655484849) (9384993214642277612075625640142605505475513449286100500895639648704459588788894649773935490452961223819886579856430001) := by simp only [q11EdgeS005G011082P06LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G011082P06LogY = N3.frac (77209329113) (626965143001) := by simp only [q11EdgeS005G011082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (626965143001 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (626965143001 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (393085290538264379286001 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (77209329113 : Int) * (77209329113 : Int) * (393085290538264379286001 : Int) = (5961280502079549366769 : Int) * 626965143001 * 626965143001 := by decide +kernel
  have hBridge8 : (q11EdgeS005G011082P06LogY * q11EdgeS005G011082P06LogY) = N3.frac (5961280502079549366769) (393085290538264379286001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082P06LogY ^ 2) = (q11EdgeS005G011082P06LogY * q11EdgeS005G011082P06LogY) := pow_two q11EdgeS005G011082P06LogY
  have hBridge10 : (q11EdgeS005G011082P06LogY ^ 2) = N3.frac (5961280502079549366769) (393085290538264379286001) := hBridge9.trans hBridge8
  have hInt11 : (9384993214642277612075625640142605505475513449286100500895639648704459588788894649773935490452961223819886579856430001 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (393085290538264379286001 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3689102784477299488686011517077287302034516824664710772021340972501945070426701332445009754316197029908713950065501566038351875370753215716001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7528315094406967457077482011011276385150492109734153447242734393703847952904833475496480654802044606655484849 : Int) * (5961280502079549366769 : Int) * (3689102784477299488686011517077287302034516824664710772021340972501945070426701332445009754316197029908713950065501566038351875370753215716001 : Int) = (44878397985799417053422094130289375098275606671220218350622280970011978334079396304206301334186759697367162389206049700678623582881 : Int) * 9384993214642277612075625640142605505475513449286100500895639648704459588788894649773935490452961223819886579856430001 * 393085290538264379286001 := by decide +kernel
  have hBridge15 : (q11EdgeS005G011082P06LogP5 * (q11EdgeS005G011082P06LogY ^ 2)) = N3.frac (44878397985799417053422094130289375098275606671220218350622280970011978334079396304206301334186759697367162389206049700678623582881) (3689102784477299488686011517077287302034516824664710772021340972501945070426701332445009754316197029908713950065501566038351875370753215716001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3689102784477299488686011517077287302034516824664710772021340972501945070426701332445009754316197029908713950065501566038351875370753215716001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3689102784477299488686011517077287302034516824664710772021340972501945070426701332445009754316197029908713950065501566038351875370753215716001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (44878397985799417053422094130289375098275606671220218350622280970011978334079396304206301334186759697367162389206049700678623582881 : Int) * 3689102784477299488686011517077287302034516824664710772021340972501945070426701332445009754316197029908713950065501566038351875370753215716001 = (44878397985799417053422094130289375098275606671220218350622280970011978334079396304206301334186759697367162389206049700678623582881 : Int) * 3689102784477299488686011517077287302034516824664710772021340972501945070426701332445009754316197029908713950065501566038351875370753215716001 := by decide +kernel
  have hBridge19 : (q11EdgeS005G011082P06LogP5 * (q11EdgeS005G011082P06LogY ^ 2)) = q11EdgeS005G011082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082P06LogY ^ 2) 5 q11EdgeS005G011082P06LogP5 q11EdgeS005G011082P06LogP6 q11EdgeS005G011082P06LogP5_exact hBridge19
def q11EdgeS005G011082P06LogPositive : QI := ⟨((68046561949 : Rat) / 274877906944), ((68046561951 : Rat) / 274877906944)⟩
theorem q11EdgeS005G011082P06LogPositive_exact : logPos q11EdgeS005G011082P06LogArgument q11EdgeS005G011082P06LogK = q11EdgeS005G011082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G011082P06LogArgument q11EdgeS005G011082P06LogK q11EdgeS005G011082P06LogDown q11EdgeS005G011082P06LogUp q11EdgeS005G011082P06LogY q11EdgeS005G011082P06LogH0 q11EdgeS005G011082P06LogP6 q11EdgeS005G011082P06LogPositive
    q11EdgeS005G011082P06LogDown_exact q11EdgeS005G011082P06LogUp_exact q11EdgeS005G011082P06LogY_exact q11EdgeS005G011082P06LogH0_exact q11EdgeS005G011082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G011082P06LogDown = N3.frac (352087236057) (274877906944) := by simp only [q11EdgeS005G011082P06LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G011082P06LogUp = N3.frac (1408348944229) (1099511627776) := by simp only [q11EdgeS005G011082P06LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G011082P06LogY = N3.frac (77209329113) (626965143001) := by simp only [q11EdgeS005G011082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G011082P06LogH0 = N3.frac (4669271593257239536535062966299153612106442268098119881687955166809052446768333874410503996293321260326132145192897325044) (4645571641247927417977434691870589725210379157396619747943341626108707496450502851638098067774215805790843857028932850495) := by simp only [q11EdgeS005G011082P06LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G011082P06LogP6 = N3.frac (44878397985799417053422094130289375098275606671220218350622280970011978334079396304206301334186759697367162389206049700678623582881) (3689102784477299488686011517077287302034516824664710772021340972501945070426701332445009754316197029908713950065501566038351875370753215716001) := by simp only [q11EdgeS005G011082P06LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 274877906944 < (352087236057 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G011082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (626965143001 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 626965143001 ≤ (77209329113 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G011082P06LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (626965143001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4645571641247927417977434691870589725210379157396619747943341626108707496450502851638098067774215805790843857028932850495 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2912611488376397083707091039779782659252726663226601587143317758259041670683370220295638442161723002458290862718607283605024228635495 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (77209329113 : Int) * (4669271593257239536535062966299153612106442268098119881687955166809052446768333874410503996293321260326132145192897325044 : Int) * (2912611488376397083707091039779782659252726663226601587143317758259041670683370220295638442161723002458290862718607283605024228635495 : Int) = (360511327161780079046211264229169378850469042265121918521773952442148944390214203376027011914012773272360286512527110439339533205972 : Int) * 626965143001 * 4645571641247927417977434691870589725210379157396619747943341626108707496450502851638098067774215805790843857028932850495 := by decide +kernel
  have hBridge21 : (q11EdgeS005G011082P06LogY * q11EdgeS005G011082P06LogH0) = N3.frac (360511327161780079046211264229169378850469042265121918521773952442148944390214203376027011914012773272360286512527110439339533205972) (2912611488376397083707091039779782659252726663226601587143317758259041670683370220295638442161723002458290862718607283605024228635495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (2912611488376397083707091039779782659252726663226601587143317758259041670683370220295638442161723002458290862718607283605024228635495 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2912611488376397083707091039779782659252726663226601587143317758259041670683370220295638442161723002458290862718607283605024228635495 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (360511327161780079046211264229169378850469042265121918521773952442148944390214203376027011914012773272360286512527110439339533205972 : Int) * (2912611488376397083707091039779782659252726663226601587143317758259041670683370220295638442161723002458290862718607283605024228635495 : Int) = (721022654323560158092422528458338757700938084530243837043547904884297888780428406752054023828025546544720573025054220878679066411944 : Int) * 1 * 2912611488376397083707091039779782659252726663226601587143317758259041670683370220295638442161723002458290862718607283605024228635495 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G011082P06LogY * q11EdgeS005G011082P06LogH0)) = N3.frac (721022654323560158092422528458338757700938084530243837043547904884297888780428406752054023828025546544720573025054220878679066411944) (2912611488376397083707091039779782659252726663226601587143317758259041670683370220295638442161723002458290862718607283605024228635495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (626965143001 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (3689102784477299488686011517077287302034516824664710772021340972501945070426701332445009754316197029908713950065501566038351875370753215716001 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (2312938854815197356962329392392694386889232319213850833058665152648462399830723816985102781583694347827208315678820762668024728592180819784463167568859001 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (77209329113 : Int) * (44878397985799417053422094130289375098275606671220218350622280970011978334079396304206301334186759697367162389206049700678623582881 : Int) * (2312938854815197356962329392392694386889232319213850833058665152648462399830723816985102781583694347827208315678820762668024728592180819784463167568859001 : Int) = (3465031000149783491681211168611177863889868034257980223932917719764411718748161573123820185959676527681065520507125290110330987654502361714553 : Int) * 626965143001 * 3689102784477299488686011517077287302034516824664710772021340972501945070426701332445009754316197029908713950065501566038351875370753215716001 := by decide +kernel
  have hBridge31 : (q11EdgeS005G011082P06LogY * q11EdgeS005G011082P06LogP6) = N3.frac (3465031000149783491681211168611177863889868034257980223932917719764411718748161573123820185959676527681065520507125290110330987654502361714553) (2312938854815197356962329392392694386889232319213850833058665152648462399830723816985102781583694347827208315678820762668024728592180819784463167568859001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (626965143001 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (626965143001 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (393085290538264379286001 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (77209329113 : Int) * (77209329113 : Int) * (393085290538264379286001 : Int) = (5961280502079549366769 : Int) * 626965143001 * 626965143001 := by decide +kernel
  have hBridge36 : (q11EdgeS005G011082P06LogY * q11EdgeS005G011082P06LogY) = N3.frac (5961280502079549366769) (393085290538264379286001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G011082P06LogY ^ 2) = (q11EdgeS005G011082P06LogY * q11EdgeS005G011082P06LogY) := pow_two q11EdgeS005G011082P06LogY
  have hBridge38 : (q11EdgeS005G011082P06LogY ^ 2) = N3.frac (5961280502079549366769) (393085290538264379286001) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (393085290538264379286001 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (393085290538264379286001 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 393085290538264379286001 - (5961280502079549366769 : Int) * 1) * (393085290538264379286001 : Int) = (387124010036184829919232 : Int) * 1 * 393085290538264379286001 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G011082P06LogY ^ 2)) = N3.frac (387124010036184829919232) (393085290538264379286001) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (2312938854815197356962329392392694386889232319213850833058665152648462399830723816985102781583694347827208315678820762668024728592180819784463167568859001 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (393085290538264379286001 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (2277862301126730464090294643531052524021170693259143233555723672837324872808563131541330094607080925331600141770730397454260891980773269720799841701855232 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (387124010036184829919232 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (3465031000149783491681211168611177863889868034257980223932917719764411718748161573123820185959676527681065520507125290110330987654502361714553 : Int) * 393085290538264379286001 * (2277862301126730464090294643531052524021170693259143233555723672837324872808563131541330094607080925331600141770730397454260891980773269720799841701855232 : Int) = (3465031000149783491681211168611177863889868034257980223932917719764411718748161573123820185959676527681065520507125290110330987654502361714553 : Int) * 2312938854815197356962329392392694386889232319213850833058665152648462399830723816985102781583694347827208315678820762668024728592180819784463167568859001 * (387124010036184829919232 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G011082P06LogY * q11EdgeS005G011082P06LogP6) / ((1 : Rat) - (q11EdgeS005G011082P06LogY ^ 2))) = N3.frac (3465031000149783491681211168611177863889868034257980223932917719764411718748161573123820185959676527681065520507125290110330987654502361714553) (2277862301126730464090294643531052524021170693259143233555723672837324872808563131541330094607080925331600141770730397454260891980773269720799841701855232) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (2277862301126730464090294643531052524021170693259143233555723672837324872808563131541330094607080925331600141770730397454260891980773269720799841701855232 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (1138931150563365232045147321765526262010585346629571616777861836418662436404281565770665047303540462665800070885365198727130445990386634860399920850927616 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (3465031000149783491681211168611177863889868034257980223932917719764411718748161573123820185959676527681065520507125290110330987654502361714553 : Int) * (1138931150563365232045147321765526262010585346629571616777861836418662436404281565770665047303540462665800070885365198727130445990386634860399920850927616 : Int) = (3465031000149783491681211168611177863889868034257980223932917719764411718748161573123820185959676527681065520507125290110330987654502361714553 : Int) * 1 * 2277862301126730464090294643531052524021170693259143233555723672837324872808563131541330094607080925331600141770730397454260891980773269720799841701855232 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G011082P06LogY * q11EdgeS005G011082P06LogP6) / ((1 : Rat) - (q11EdgeS005G011082P06LogY ^ 2)))) = N3.frac (3465031000149783491681211168611177863889868034257980223932917719764411718748161573123820185959676527681065520507125290110330987654502361714553) (1138931150563365232045147321765526262010585346629571616777861836418662436404281565770665047303540462665800070885365198727130445990386634860399920850927616) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS005G011082P06LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G011082P06LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS005G011082P06LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G011082P06LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1408348944229 : Int) * 274877906944 - (352087236057 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge70 : (q11EdgeS005G011082P06LogUp - q11EdgeS005G011082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1408348944228 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (352087236057 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 274877906944 * (1408348944228 : Int) = (1 : Int) * 1099511627776 * (352087236057 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G011082P06LogUp - q11EdgeS005G011082P06LogDown) / q11EdgeS005G011082P06LogDown) = N3.frac (1) (1408348944228) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (2912611488376397083707091039779782659252726663226601587143317758259041670683370220295638442161723002458290862718607283605024228635495 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (1138931150563365232045147321765526262010585346629571616777861836418662436404281565770665047303540462665800070885365198727130445990386634860399920850927616 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (187923639842955263287449308091311833231746582193879316768347203009079302006706458352159732805084176339857011696085257789976523588413794751965986940403056640 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((721022654323560158092422528458338757700938084530243837043547904884297888780428406752054023828025546544720573025054220878679066411944 : Int) * 1138931150563365232045147321765526262010585346629571616777861836418662436404281565770665047303540462665800070885365198727130445990386634860399920850927616 - (3465031000149783491681211168611177863889868034257980223932917719764411718748161573123820185959676527681065520507125290110330987654502361714553 : Int) * 2912611488376397083707091039779782659252726663226601587143317758259041670683370220295638442161723002458290862718607283605024228635495) * (187923639842955263287449308091311833231746582193879316768347203009079302006706458352159732805084176339857011696085257789976523588413794751965986940403056640 : Int) = (46520863544206691216905917624218157565717805535185420294572090839140690916901316388564881138004083903869491172898066596294681856071453138067965905910449923 : Int) * 2912611488376397083707091039779782659252726663226601587143317758259041670683370220295638442161723002458290862718607283605024228635495 * 1138931150563365232045147321765526262010585346629571616777861836418662436404281565770665047303540462665800070885365198727130445990386634860399920850927616 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G011082P06LogY * q11EdgeS005G011082P06LogH0)) - ((2 : Rat) * ((q11EdgeS005G011082P06LogY * q11EdgeS005G011082P06LogP6) / ((1 : Rat) - (q11EdgeS005G011082P06LogY ^ 2))))) = N3.frac (46520863544206691216905917624218157565717805535185420294572090839140690916901316388564881138004083903869491172898066596294681856071453138067965905910449923) (187923639842955263287449308091311833231746582193879316768347203009079302006706458352159732805084176339857011696085257789976523588413794751965986940403056640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G011082P06LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (187923639842955263287449308091311833231746582193879316768347203009079302006706458352159732805084176339857011696085257789976523588413794751965986940403056640 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (187923639842955263287449308091311833231746582193879316768347203009079302006706458352159732805084176339857011696085257789976523588413794751965986940403056640 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((46520863544206691216905917624218157565717805535185420294572090839140690916901316388564881138004083903869491172898066596294681856071453138067965905910449923 : Int) * 1 + (0 : Int) * 187923639842955263287449308091311833231746582193879316768347203009079302006706458352159732805084176339857011696085257789976523588413794751965986940403056640) * (187923639842955263287449308091311833231746582193879316768347203009079302006706458352159732805084176339857011696085257789976523588413794751965986940403056640 : Int) = (46520863544206691216905917624218157565717805535185420294572090839140690916901316388564881138004083903869491172898066596294681856071453138067965905910449923 : Int) * 187923639842955263287449308091311833231746582193879316768347203009079302006706458352159732805084176339857011696085257789976523588413794751965986940403056640 * 1 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G011082P06LogY * q11EdgeS005G011082P06LogH0)) - ((2 : Rat) * ((q11EdgeS005G011082P06LogY * q11EdgeS005G011082P06LogP6) / ((1 : Rat) - (q11EdgeS005G011082P06LogY ^ 2))))) + ((q11EdgeS005G011082P06LogK : Rat) * L2.lo)) = N3.frac (46520863544206691216905917624218157565717805535185420294572090839140690916901316388564881138004083903869491172898066596294681856071453138067965905910449923) (187923639842955263287449308091311833231746582193879316768347203009079302006706458352159732805084176339857011696085257789976523588413794751965986940403056640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (2912611488376397083707091039779782659252726663226601587143317758259041670683370220295638442161723002458290862718607283605024228635495 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1138931150563365232045147321765526262010585346629571616777861836418662436404281565770665047303540462665800070885365198727130445990386634860399920850927616 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (187923639842955263287449308091311833231746582193879316768347203009079302006706458352159732805084176339857011696085257789976523588413794751965986940403056640 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((721022654323560158092422528458338757700938084530243837043547904884297888780428406752054023828025546544720573025054220878679066411944 : Int) * 1138931150563365232045147321765526262010585346629571616777861836418662436404281565770665047303540462665800070885365198727130445990386634860399920850927616 + (3465031000149783491681211168611177863889868034257980223932917719764411718748161573123820185959676527681065520507125290110330987654502361714553 : Int) * 2912611488376397083707091039779782659252726663226601587143317758259041670683370220295638442161723002458290862718607283605024228635495) * (187923639842955263287449308091311833231746582193879316768347203009079302006706458352159732805084176339857011696085257789976523588413794751965986940403056640 : Int) = (46520863545350151446955346176472957251359494230269076745877224313038553764423572255751774457134944565236184427032818218062033201807862363993951685276252413 : Int) * 2912611488376397083707091039779782659252726663226601587143317758259041670683370220295638442161723002458290862718607283605024228635495 * 1138931150563365232045147321765526262010585346629571616777861836418662436404281565770665047303540462665800070885365198727130445990386634860399920850927616 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G011082P06LogY * q11EdgeS005G011082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G011082P06LogY * q11EdgeS005G011082P06LogP6) / ((1 : Rat) - (q11EdgeS005G011082P06LogY ^ 2))))) = N3.frac (46520863545350151446955346176472957251359494230269076745877224313038553764423572255751774457134944565236184427032818218062033201807862363993951685276252413) (187923639842955263287449308091311833231746582193879316768347203009079302006706458352159732805084176339857011696085257789976523588413794751965986940403056640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (187923639842955263287449308091311833231746582193879316768347203009079302006706458352159732805084176339857011696085257789976523588413794751965986940403056640 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1408348944228 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (187923639842955263287449308091311833231746582193879316768347203009079302006706458352159732805084176339857011696085257789976523588413794751965986940403056640 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((46520863545350151446955346176472957251359494230269076745877224313038553764423572255751774457134944565236184427032818218062033201807862363993951685276252413 : Int) * 1408348944228 + (1 : Int) * 187923639842955263287449308091311833231746582193879316768347203009079302006706458352159732805084176339857011696085257789976523588413794751965986940403056640) * (187923639842955263287449308091311833231746582193879316768347203009079302006706458352159732805084176339857011696085257789976523588413794751965986940403056640 : Int) = (46520863545483586871899671612343162376257081446946179389262669216014577698681264179718561412518732112548450963977557277895975003767872775122240514393815293 : Int) * 187923639842955263287449308091311833231746582193879316768347203009079302006706458352159732805084176339857011696085257789976523588413794751965986940403056640 * 1408348944228 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G011082P06LogY * q11EdgeS005G011082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G011082P06LogY * q11EdgeS005G011082P06LogP6) / ((1 : Rat) - (q11EdgeS005G011082P06LogY ^ 2))))) + ((q11EdgeS005G011082P06LogUp - q11EdgeS005G011082P06LogDown) / q11EdgeS005G011082P06LogDown)) = N3.frac (46520863545483586871899671612343162376257081446946179389262669216014577698681264179718561412518732112548450963977557277895975003767872775122240514393815293) (187923639842955263287449308091311833231746582193879316768347203009079302006706458352159732805084176339857011696085257789976523588413794751965986940403056640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G011082P06LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (187923639842955263287449308091311833231746582193879316768347203009079302006706458352159732805084176339857011696085257789976523588413794751965986940403056640 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (187923639842955263287449308091311833231746582193879316768347203009079302006706458352159732805084176339857011696085257789976523588413794751965986940403056640 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((46520863545483586871899671612343162376257081446946179389262669216014577698681264179718561412518732112548450963977557277895975003767872775122240514393815293 : Int) * 1 + (0 : Int) * 187923639842955263287449308091311833231746582193879316768347203009079302006706458352159732805084176339857011696085257789976523588413794751965986940403056640) * (187923639842955263287449308091311833231746582193879316768347203009079302006706458352159732805084176339857011696085257789976523588413794751965986940403056640 : Int) = (46520863545483586871899671612343162376257081446946179389262669216014577698681264179718561412518732112548450963977557277895975003767872775122240514393815293 : Int) * 187923639842955263287449308091311833231746582193879316768347203009079302006706458352159732805084176339857011696085257789976523588413794751965986940403056640 * 1 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G011082P06LogY * q11EdgeS005G011082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G011082P06LogY * q11EdgeS005G011082P06LogP6) / ((1 : Rat) - (q11EdgeS005G011082P06LogY ^ 2))))) + ((q11EdgeS005G011082P06LogUp - q11EdgeS005G011082P06LogDown) / q11EdgeS005G011082P06LogDown)) + ((q11EdgeS005G011082P06LogK : Rat) * L2.hi)) = N3.frac (46520863545483586871899671612343162376257081446946179389262669216014577698681264179718561412518732112548450963977557277895975003767872775122240514393815293) (187923639842955263287449308091311833231746582193879316768347203009079302006706458352159732805084176339857011696085257789976523588413794751965986940403056640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (187923639842955263287449308091311833231746582193879316768347203009079302006706458352159732805084176339857011696085257789976523588413794751965986940403056640 : Nat) := by decide +kernel
  have hInt113 : (272186247796 : Int) * 187923639842955263287449308091311833231746582193879316768347203009079302006706458352159732805084176339857011696085257789976523588413794751965986940403056640 ≤ (46520863544206691216905917624218157565717805535185420294572090839140690916901316388564881138004083903869491172898066596294681856071453138067965905910449923 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (46520863544206691216905917624218157565717805535185420294572090839140690916901316388564881138004083903869491172898066596294681856071453138067965905910449923 : Int) * 1099511627776 < ((272186247796 : Int)+1) * 187923639842955263287449308091311833231746582193879316768347203009079302006706458352159732805084176339857011696085257789976523588413794751965986940403056640 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G011082P06LogY * q11EdgeS005G011082P06LogH0)) - ((2 : Rat) * ((q11EdgeS005G011082P06LogY * q11EdgeS005G011082P06LogP6) / ((1 : Rat) - (q11EdgeS005G011082P06LogY ^ 2))))) + ((q11EdgeS005G011082P06LogK : Rat) * L2.lo))) = N3.frac (272186247796) 1099511627776 := root129_rdn_cert (272186247796 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (187923639842955263287449308091311833231746582193879316768347203009079302006706458352159732805084176339857011696085257789976523588413794751965986940403056640 : Nat) := by decide +kernel
  have hInt117 : ((272186247804 : Int)-1) * 187923639842955263287449308091311833231746582193879316768347203009079302006706458352159732805084176339857011696085257789976523588413794751965986940403056640 < (46520863545483586871899671612343162376257081446946179389262669216014577698681264179718561412518732112548450963977557277895975003767872775122240514393815293 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (46520863545483586871899671612343162376257081446946179389262669216014577698681264179718561412518732112548450963977557277895975003767872775122240514393815293 : Int) * 1099511627776 ≤ (272186247804 : Int) * 187923639842955263287449308091311833231746582193879316768347203009079302006706458352159732805084176339857011696085257789976523588413794751965986940403056640 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G011082P06LogY * q11EdgeS005G011082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G011082P06LogY * q11EdgeS005G011082P06LogP6) / ((1 : Rat) - (q11EdgeS005G011082P06LogY ^ 2))))) + ((q11EdgeS005G011082P06LogUp - q11EdgeS005G011082P06LogDown) / q11EdgeS005G011082P06LogDown)) + ((q11EdgeS005G011082P06LogK : Rat) * L2.hi))) = N3.frac (272186247804) 1099511627776 := root129_rup_cert (272186247804 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G011082P06LogPositive.lo = N3.frac (68046561949) (274877906944) := by simp only [q11EdgeS005G011082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G011082P06LogPositive.hi = N3.frac (68046561951) (274877906944) := by simp only [q11EdgeS005G011082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (272186247796 : Int) * 274877906944 = (68046561949 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G011082P06LogY * q11EdgeS005G011082P06LogH0)) - ((2 : Rat) * ((q11EdgeS005G011082P06LogY * q11EdgeS005G011082P06LogP6) / ((1 : Rat) - (q11EdgeS005G011082P06LogY ^ 2))))) + ((q11EdgeS005G011082P06LogK : Rat) * L2.lo))) = q11EdgeS005G011082P06LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (272186247804 : Int) * 274877906944 = (68046561951 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G011082P06LogY * q11EdgeS005G011082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G011082P06LogY * q11EdgeS005G011082P06LogP6) / ((1 : Rat) - (q11EdgeS005G011082P06LogY ^ 2))))) + ((q11EdgeS005G011082P06LogUp - q11EdgeS005G011082P06LogDown) / q11EdgeS005G011082P06LogDown)) + ((q11EdgeS005G011082P06LogK : Rat) * L2.hi))) = q11EdgeS005G011082P06LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G011082P06LogValue : QI := ⟨((68046561949 : Rat) / 274877906944), ((68046561951 : Rat) / 274877906944)⟩
theorem q11EdgeS005G011082P06LogValue_exact : logI q11EdgeS005G011082P06LogArgument = q11EdgeS005G011082P06LogValue := by
  refine q11LogI082_exact q11EdgeS005G011082P06LogArgument q11EdgeS005G011082P06LogK q11EdgeS005G011082P06LogPositive q11EdgeS005G011082P06LogValue q11EdgeS005G011082P06LogK_exact q11EdgeS005G011082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G011082P06LogArgument = N3.frac (727983421243602722907603610743351461272801) (568343690507555038615793327924970025000000) := by simp only [q11EdgeS005G011082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (568343690507555038615793327924970025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 568343690507555038615793327924970025000000 < (727983421243602722907603610743351461272801 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G011082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G011082P06LogPositive.lo = N3.frac (68046561949) (274877906944) := by simp only [q11EdgeS005G011082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G011082P06LogPositive.hi = N3.frac (68046561951) (274877906944) := by simp only [q11EdgeS005G011082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G011082P06LogValue.lo = N3.frac (68046561949) (274877906944) := by simp only [q11EdgeS005G011082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G011082P06LogValue.hi = N3.frac (68046561951) (274877906944) := by simp only [q11EdgeS005G011082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (68046561949 : Int) * 274877906944 = (68046561949 : Int) * 274877906944 := by decide +kernel
  have hBridge16 : q11EdgeS005G011082P06LogPositive.lo = q11EdgeS005G011082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (68046561951 : Int) * 274877906944 = (68046561951 : Int) * 274877906944 := by decide +kernel
  have hBridge20 : q11EdgeS005G011082P06LogPositive.hi = q11EdgeS005G011082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G011082P06AtanMagnitude : Rat := ((68181864059886875151 : Rat) / 850490831612500000000)
def q11EdgeS005G011082P06AtanReduced : Rat := ((68181864059886875151 : Rat) / 850490831612500000000)
def q11EdgeS005G011082P06AtanRatio : Rat := ((68181864059886875151 : Rat) / 850490831612500000000)
def q11EdgeS005G011082P06AtanDown : Rat := ((22036319955 : Rat) / 274877906944)
def q11EdgeS005G011082P06AtanUp : Rat := ((88145279821 : Rat) / 1099511627776)
def q11EdgeS005G011082P06AtanIndex : Nat := 0
theorem q11EdgeS005G011082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G011082P06AtanArgument = q11EdgeS005G011082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS005G011082P06AtanArgument = N3.frac (-68181864059886875151) (850490831612500000000) := by simp only [q11EdgeS005G011082P06AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (850490831612500000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-68181864059886875151 : Int) * 1 < (0 : Int) * 850490831612500000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G011082P06AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G011082P06AtanArgument) = N3.frac (68181864059886875151) (850490831612500000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-68181864059886875151) (850490831612500000000))
  have hBridge8 : q11EdgeS005G011082P06AtanMagnitude = N3.frac (68181864059886875151) (850490831612500000000) := by simp only [q11EdgeS005G011082P06AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (850490831612500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (850490831612500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (68181864059886875151 : Int) * 850490831612500000000 = (68181864059886875151 : Int) * 850490831612500000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G011082P06AtanArgument) = q11EdgeS005G011082P06AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G011082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS005G011082P06AtanMagnitude = q11EdgeS005G011082P06AtanReduced := by
  have hBridge1 : q11EdgeS005G011082P06AtanMagnitude = N3.frac (68181864059886875151) (850490831612500000000) := by simp only [q11EdgeS005G011082P06AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (850490831612500000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (68181864059886875151 : Int) * 1 ≤ (1 : Int) * 850490831612500000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G011082P06AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G011082P06AtanReduced = N3.frac (68181864059886875151) (850490831612500000000) := by simp only [q11EdgeS005G011082P06AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (850490831612500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (850490831612500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (68181864059886875151 : Int) * 850490831612500000000 = (68181864059886875151 : Int) * 850490831612500000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G011082P06AtanMagnitude = q11EdgeS005G011082P06AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G011082P06AtanIndex_exact : atIdx q11EdgeS005G011082P06AtanReduced = q11EdgeS005G011082P06AtanIndex := by
  have hBridge1 : q11EdgeS005G011082P06AtanReduced = N3.frac (68181864059886875151) (850490831612500000000) := by simp only [q11EdgeS005G011082P06AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (850490831612500000000 : Int) := by decide +kernel
  have hInt11 : 0 < (8 : Int) := by decide +kernel
  have hInt12 : (68181864059886875151 : Int) * 8 < (1 : Int) * 850490831612500000000 := by decide +kernel
  have hBridge13 : q11EdgeS005G011082P06AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS005G011082P06AtanIndex]
theorem q11EdgeS005G011082P06AtanRatio_exact : (q11EdgeS005G011082P06AtanReduced - (q11EdgeS005G011082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS005G011082P06AtanReduced * ((q11EdgeS005G011082P06AtanIndex : Rat) / 4)) = q11EdgeS005G011082P06AtanRatio := by
  have hBridge1 : q11EdgeS005G011082P06AtanReduced = N3.frac (68181864059886875151) (850490831612500000000) := by simp only [q11EdgeS005G011082P06AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS005G011082P06AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS005G011082P06AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS005G011082P06AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G011082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (850490831612500000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (850490831612500000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((68181864059886875151 : Int) * 1 - (0 : Int) * 850490831612500000000) * (850490831612500000000 : Int) = (68181864059886875151 : Int) * 850490831612500000000 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeS005G011082P06AtanReduced - ((q11EdgeS005G011082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (68181864059886875151) (850490831612500000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (850490831612500000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (68181864059886875151 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 850490831612500000000 * 1 := by decide +kernel
  have hBridge22 : (q11EdgeS005G011082P06AtanReduced * ((q11EdgeS005G011082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G011082P06AtanReduced * ((q11EdgeS005G011082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (850490831612500000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (850490831612500000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (68181864059886875151 : Int) * 1 * (850490831612500000000 : Int) = (68181864059886875151 : Int) * 850490831612500000000 * (1 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G011082P06AtanReduced - ((q11EdgeS005G011082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G011082P06AtanReduced * ((q11EdgeS005G011082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (68181864059886875151) (850490831612500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G011082P06AtanRatio = N3.frac (68181864059886875151) (850490831612500000000) := by simp only [q11EdgeS005G011082P06AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (850490831612500000000 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (850490831612500000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (68181864059886875151 : Int) * 850490831612500000000 = (68181864059886875151 : Int) * 850490831612500000000 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G011082P06AtanReduced - ((q11EdgeS005G011082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G011082P06AtanReduced * ((q11EdgeS005G011082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G011082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G011082P06AtanDown_exact : rdn q11EdgeS005G011082P06AtanRatio = q11EdgeS005G011082P06AtanDown := by
  have hBridge1 : q11EdgeS005G011082P06AtanRatio = N3.frac (68181864059886875151) (850490831612500000000) := by simp only [q11EdgeS005G011082P06AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (850490831612500000000 : Nat) := by decide +kernel
  have hInt3 : (88145279820 : Int) * 850490831612500000000 ≤ (68181864059886875151 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (68181864059886875151 : Int) * 1099511627776 < ((88145279820 : Int)+1) * 850490831612500000000 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G011082P06AtanRatio) = N3.frac (88145279820) 1099511627776 := root129_rdn_cert (88145279820 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G011082P06AtanDown = N3.frac (22036319955) (274877906944) := by simp only [q11EdgeS005G011082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (88145279820 : Int) * 274877906944 = (22036319955 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G011082P06AtanRatio) = q11EdgeS005G011082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G011082P06AtanUp_exact : rup q11EdgeS005G011082P06AtanRatio = q11EdgeS005G011082P06AtanUp := by
  have hBridge1 : q11EdgeS005G011082P06AtanRatio = N3.frac (68181864059886875151) (850490831612500000000) := by simp only [q11EdgeS005G011082P06AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (850490831612500000000 : Nat) := by decide +kernel
  have hInt3 : ((88145279821 : Int)-1) * 850490831612500000000 < (68181864059886875151 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (68181864059886875151 : Int) * 1099511627776 ≤ (88145279821 : Int) * 850490831612500000000 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G011082P06AtanRatio) = N3.frac (88145279821) 1099511627776 := root129_rup_cert (88145279821 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G011082P06AtanUp = N3.frac (88145279821) (1099511627776) := by simp only [q11EdgeS005G011082P06AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (88145279821 : Int) * 1099511627776 = (88145279821 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G011082P06AtanRatio) = q11EdgeS005G011082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G011082P06AtanH0 : Rat := ((189217489446162025094659348179419746448394269976581073732436702723591809912757265557276242362532008494541790471664577 : Rat) / (77 * 2 ^ 380))
def q11EdgeS005G011082P06AtanH1 : Rat := ((2499995117500920445327580015622031060482605391034253279178499413907233129139090592369364964277 : Rat) / (231 * 2 ^ 304))
def q11EdgeS005G011082P06AtanH2 : Rat := ((33062936924012167509714408745428388220487414709898805004498737716645237 : Rat) / (385 * 2 ^ 228))
def q11EdgeS005G011082P06AtanH3 : Rat := ((62486638494611988920821345404209945182983424631 : Rat) / (77 * 2 ^ 152))
def q11EdgeS005G011082P06AtanH4 : Rat := ((826766106410625376792271 : Rat) / (99 * 2 ^ 76))
def q11EdgeS005G011082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G011082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G011082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G011082P06AtanP1 : Rat := ((485599397159131202025 : Rat) / (1 * 2 ^ 76))
def q11EdgeS005G011082P06AtanP2 : Rat := ((235806774521311640519773097307921364100625 : Rat) / (1 * 2 ^ 152))
def q11EdgeS005G011082P06AtanP3 : Rat := ((114507627553588111760697047965085126485547765546635139303765625 : Rat) / (1 * 2 ^ 228))
def q11EdgeS005G011082P06AtanP4 : Rat := ((55604834910144708670996581117755174869603800573237778746908518240839670515125390625 : Rat) / (1 * 2 ^ 304))
def q11EdgeS005G011082P06AtanP5 : Rat := ((27001674311499283931029621537352625118242958233936645117845903850051795536200024281266307478753916015625 : Rat) / (1 * 2 ^ 380))
def q11EdgeS005G011082P06AtanP6 : Rat := ((13111996767951251332716219139548158604905585889251029505187174333803796789527341044553316572811586126803500382867304931640625 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS005G011082P06AtanH6_exact : hsum (-q11EdgeS005G011082P06AtanDown ^ 2) 6 0 = q11EdgeS005G011082P06AtanH6 := by
  have hBridge1 : q11EdgeS005G011082P06AtanDown = N3.frac (22036319955) (274877906944) := by simp only [q11EdgeS005G011082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22036319955 : Int) * (22036319955 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (485599397159131202025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G011082P06AtanDown * q11EdgeS005G011082P06AtanDown) = N3.frac (485599397159131202025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082P06AtanDown ^ 2) = (q11EdgeS005G011082P06AtanDown * q11EdgeS005G011082P06AtanDown) := pow_two q11EdgeS005G011082P06AtanDown
  have hBridge8 : (q11EdgeS005G011082P06AtanDown ^ 2) = N3.frac (485599397159131202025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G011082P06AtanDown ^ 2)) = N3.frac (-485599397159131202025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (485599397159131202025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G011082P06AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G011082P06AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G011082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G011082P06AtanH5_exact : hsum (-q11EdgeS005G011082P06AtanDown ^ 2) 5 1 = q11EdgeS005G011082P06AtanH5 := by
  have hBridge1 : q11EdgeS005G011082P06AtanDown = N3.frac (22036319955) (274877906944) := by simp only [q11EdgeS005G011082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22036319955 : Int) * (22036319955 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (485599397159131202025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G011082P06AtanDown * q11EdgeS005G011082P06AtanDown) = N3.frac (485599397159131202025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082P06AtanDown ^ 2) = (q11EdgeS005G011082P06AtanDown * q11EdgeS005G011082P06AtanDown) := pow_two q11EdgeS005G011082P06AtanDown
  have hBridge8 : (q11EdgeS005G011082P06AtanDown ^ 2) = N3.frac (485599397159131202025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G011082P06AtanDown ^ 2)) = N3.frac (-485599397159131202025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (485599397159131202025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G011082P06AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G011082P06AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G011082P06AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G011082P06AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-485599397159131202025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G011082P06AtanDown ^ 2)) * q11EdgeS005G011082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G011082P06AtanDown ^ 2)) * q11EdgeS005G011082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G011082P06AtanDown ^ 2)) * q11EdgeS005G011082P06AtanH6)) = q11EdgeS005G011082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G011082P06AtanDown ^ 2) 5 0 q11EdgeS005G011082P06AtanH6 q11EdgeS005G011082P06AtanH5 q11EdgeS005G011082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c8b4efacfe993efa : q11EdgeS005G011082P06AtanH4 = N3.frac (826766106410625376792271) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G011082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082P06AtanH4_exact : hsum (-q11EdgeS005G011082P06AtanDown ^ 2) 4 2 = q11EdgeS005G011082P06AtanH4 := by
  have hBridge1 : q11EdgeS005G011082P06AtanDown = N3.frac (22036319955) (274877906944) := by simp only [q11EdgeS005G011082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22036319955 : Int) * (22036319955 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (485599397159131202025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G011082P06AtanDown * q11EdgeS005G011082P06AtanDown) = N3.frac (485599397159131202025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082P06AtanDown ^ 2) = (q11EdgeS005G011082P06AtanDown * q11EdgeS005G011082P06AtanDown) := pow_two q11EdgeS005G011082P06AtanDown
  have hBridge8 : (q11EdgeS005G011082P06AtanDown ^ 2) = N3.frac (485599397159131202025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G011082P06AtanDown ^ 2)) = N3.frac (-485599397159131202025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (485599397159131202025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G011082P06AtanH4 = N3.frac (826766106410625376792271) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_c8b4efacfe993efa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G011082P06AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G011082P06AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-485599397159131202025 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-485599397159131202025 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G011082P06AtanDown ^ 2)) * q11EdgeS005G011082P06AtanH5) = N3.frac (-485599397159131202025) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-485599397159131202025 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (826766106410625376792271 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G011082P06AtanDown ^ 2)) * q11EdgeS005G011082P06AtanH5)) = N3.frac (826766106410625376792271) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (826766106410625376792271 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (826766106410625376792271 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G011082P06AtanDown ^ 2)) * q11EdgeS005G011082P06AtanH5)) = q11EdgeS005G011082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G011082P06AtanDown ^ 2) 4 1 q11EdgeS005G011082P06AtanH5 q11EdgeS005G011082P06AtanH4 q11EdgeS005G011082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_30d9b2b97623b066 : q11EdgeS005G011082P06AtanH3 = N3.frac (62486638494611988920821345404209945182983424631) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G011082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082P06AtanH3_exact : hsum (-q11EdgeS005G011082P06AtanDown ^ 2) 3 3 = q11EdgeS005G011082P06AtanH3 := by
  have hBridge1 : q11EdgeS005G011082P06AtanDown = N3.frac (22036319955) (274877906944) := by simp only [q11EdgeS005G011082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22036319955 : Int) * (22036319955 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (485599397159131202025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G011082P06AtanDown * q11EdgeS005G011082P06AtanDown) = N3.frac (485599397159131202025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082P06AtanDown ^ 2) = (q11EdgeS005G011082P06AtanDown * q11EdgeS005G011082P06AtanDown) := pow_two q11EdgeS005G011082P06AtanDown
  have hBridge8 : (q11EdgeS005G011082P06AtanDown ^ 2) = N3.frac (485599397159131202025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G011082P06AtanDown ^ 2)) = N3.frac (-485599397159131202025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (485599397159131202025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G011082P06AtanH3 = N3.frac (62486638494611988920821345404209945182983424631) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_30d9b2b97623b066
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G011082P06AtanH4 = N3.frac (826766106410625376792271) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_c8b4efacfe993efa
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-485599397159131202025 : Int) * (826766106410625376792271 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-44608569207177977963319607366834402551060975 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G011082P06AtanDown ^ 2)) * q11EdgeS005G011082P06AtanH4) = N3.frac (-44608569207177977963319607366834402551060975) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-44608569207177977963319607366834402551060975 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62486638494611988920821345404209945182983424631 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G011082P06AtanDown ^ 2)) * q11EdgeS005G011082P06AtanH4)) = N3.frac (62486638494611988920821345404209945182983424631) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62486638494611988920821345404209945182983424631 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62486638494611988920821345404209945182983424631 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G011082P06AtanDown ^ 2)) * q11EdgeS005G011082P06AtanH4)) = q11EdgeS005G011082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G011082P06AtanDown ^ 2) 3 2 q11EdgeS005G011082P06AtanH4 q11EdgeS005G011082P06AtanH3 q11EdgeS005G011082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_48359dbaf93d81dd : q11EdgeS005G011082P06AtanH2 = N3.frac (33062936924012167509714408745428388220487414709898805004498737716645237) (((385 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G011082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082P06AtanH2_exact : hsum (-q11EdgeS005G011082P06AtanDown ^ 2) 2 4 = q11EdgeS005G011082P06AtanH2 := by
  have hBridge1 : q11EdgeS005G011082P06AtanDown = N3.frac (22036319955) (274877906944) := by simp only [q11EdgeS005G011082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22036319955 : Int) * (22036319955 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (485599397159131202025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G011082P06AtanDown * q11EdgeS005G011082P06AtanDown) = N3.frac (485599397159131202025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082P06AtanDown ^ 2) = (q11EdgeS005G011082P06AtanDown * q11EdgeS005G011082P06AtanDown) := pow_two q11EdgeS005G011082P06AtanDown
  have hBridge8 : (q11EdgeS005G011082P06AtanDown ^ 2) = N3.frac (485599397159131202025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G011082P06AtanDown ^ 2)) = N3.frac (-485599397159131202025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (485599397159131202025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G011082P06AtanH2 = N3.frac (33062936924012167509714408745428388220487414709898805004498737716645237) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_48359dbaf93d81dd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G011082P06AtanH3 = N3.frac (62486638494611988920821345404209945182983424631) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_30d9b2b97623b066
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-485599397159131202025 : Int) * (62486638494611988920821345404209945182983424631 : Int) * (((77 * 2 ^ 228 : Nat) : Int) : Int) = (-30343473983484143463070768355959353886709443734236058444182022077775 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G011082P06AtanDown ^ 2)) * q11EdgeS005G011082P06AtanH3) = N3.frac (-30343473983484143463070768355959353886709443734236058444182022077775) (((77 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 228 : Nat) : Int) + (-30343473983484143463070768355959353886709443734236058444182022077775 : Int) * 5) * (((385 * 2 ^ 228 : Nat) : Int) : Int) = (33062936924012167509714408745428388220487414709898805004498737716645237 : Int) * 5 * ((77 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G011082P06AtanDown ^ 2)) * q11EdgeS005G011082P06AtanH3)) = N3.frac (33062936924012167509714408745428388220487414709898805004498737716645237) (((385 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (33062936924012167509714408745428388220487414709898805004498737716645237 : Int) * ((385 * 2 ^ 228 : Nat) : Int) = (33062936924012167509714408745428388220487414709898805004498737716645237 : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G011082P06AtanDown ^ 2)) * q11EdgeS005G011082P06AtanH3)) = q11EdgeS005G011082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G011082P06AtanDown ^ 2) 2 3 q11EdgeS005G011082P06AtanH3 q11EdgeS005G011082P06AtanH2 q11EdgeS005G011082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_4c56eddbe42238ba : q11EdgeS005G011082P06AtanH1 = N3.frac (2499995117500920445327580015622031060482605391034253279178499413907233129139090592369364964277) (((231 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G011082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082P06AtanH1_exact : hsum (-q11EdgeS005G011082P06AtanDown ^ 2) 1 5 = q11EdgeS005G011082P06AtanH1 := by
  have hBridge1 : q11EdgeS005G011082P06AtanDown = N3.frac (22036319955) (274877906944) := by simp only [q11EdgeS005G011082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22036319955 : Int) * (22036319955 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (485599397159131202025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G011082P06AtanDown * q11EdgeS005G011082P06AtanDown) = N3.frac (485599397159131202025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082P06AtanDown ^ 2) = (q11EdgeS005G011082P06AtanDown * q11EdgeS005G011082P06AtanDown) := pow_two q11EdgeS005G011082P06AtanDown
  have hBridge8 : (q11EdgeS005G011082P06AtanDown ^ 2) = N3.frac (485599397159131202025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G011082P06AtanDown ^ 2)) = N3.frac (-485599397159131202025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (485599397159131202025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G011082P06AtanH1 = N3.frac (2499995117500920445327580015622031060482605391034253279178499413907233129139090592369364964277) (((231 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_4c56eddbe42238ba
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G011082P06AtanH2 = N3.frac (33062936924012167509714408745428388220487414709898805004498737716645237) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_48359dbaf93d81dd
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-485599397159131202025 : Int) * (33062936924012167509714408745428388220487414709898805004498737716645237 : Int) * (((77 * 2 ^ 304 : Nat) : Int) : Int) = (-3211068447722137651715024166107611310934556654060060535075206565788210723113409882860200985 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G011082P06AtanDown ^ 2)) * q11EdgeS005G011082P06AtanH2) = N3.frac (-3211068447722137651715024166107611310934556654060060535075206565788210723113409882860200985) (((77 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 304 : Nat) : Int) + (-3211068447722137651715024166107611310934556654060060535075206565788210723113409882860200985 : Int) * 3) * (((231 * 2 ^ 304 : Nat) : Int) : Int) = (2499995117500920445327580015622031060482605391034253279178499413907233129139090592369364964277 : Int) * 3 * ((77 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G011082P06AtanDown ^ 2)) * q11EdgeS005G011082P06AtanH2)) = N3.frac (2499995117500920445327580015622031060482605391034253279178499413907233129139090592369364964277) (((231 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (2499995117500920445327580015622031060482605391034253279178499413907233129139090592369364964277 : Int) * ((231 * 2 ^ 304 : Nat) : Int) = (2499995117500920445327580015622031060482605391034253279178499413907233129139090592369364964277 : Int) * ((231 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G011082P06AtanDown ^ 2)) * q11EdgeS005G011082P06AtanH2)) = q11EdgeS005G011082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G011082P06AtanDown ^ 2) 1 4 q11EdgeS005G011082P06AtanH2 q11EdgeS005G011082P06AtanH1 q11EdgeS005G011082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_102847ff00422a07 : q11EdgeS005G011082P06AtanH0 = N3.frac (189217489446162025094659348179419746448394269976581073732436702723591809912757265557276242362532008494541790471664577) (((77 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G011082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082P06AtanH0_exact : hsum (-q11EdgeS005G011082P06AtanDown ^ 2) 0 6 = q11EdgeS005G011082P06AtanH0 := by
  have hBridge1 : q11EdgeS005G011082P06AtanDown = N3.frac (22036319955) (274877906944) := by simp only [q11EdgeS005G011082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22036319955 : Int) * (22036319955 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (485599397159131202025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G011082P06AtanDown * q11EdgeS005G011082P06AtanDown) = N3.frac (485599397159131202025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082P06AtanDown ^ 2) = (q11EdgeS005G011082P06AtanDown * q11EdgeS005G011082P06AtanDown) := pow_two q11EdgeS005G011082P06AtanDown
  have hBridge8 : (q11EdgeS005G011082P06AtanDown ^ 2) = N3.frac (485599397159131202025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G011082P06AtanDown ^ 2)) = N3.frac (-485599397159131202025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (485599397159131202025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G011082P06AtanH0 = N3.frac (189217489446162025094659348179419746448394269976581073732436702723591809912757265557276242362532008494541790471664577) (((77 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_102847ff00422a07
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G011082P06AtanH1 = N3.frac (2499995117500920445327580015622031060482605391034253279178499413907233129139090592369364964277) (((231 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_4c56eddbe42238ba
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-485599397159131202025 : Int) * (2499995117500920445327580015622031060482605391034253279178499413907233129139090592369364964277 : Int) * (((77 * 2 ^ 380 : Nat) : Int) : Int) = (-404665373986406114433532302521394988551975262533888357064459284340726112573060510154913989101648026840106731686975 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((231 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G011082P06AtanDown ^ 2)) * q11EdgeS005G011082P06AtanH1) = N3.frac (-404665373986406114433532302521394988551975262533888357064459284340726112573060510154913989101648026840106731686975) (((77 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 380 : Nat) : Int) + (-404665373986406114433532302521394988551975262533888357064459284340726112573060510154913989101648026840106731686975 : Int) * 1) * (((77 * 2 ^ 380 : Nat) : Int) : Int) = (189217489446162025094659348179419746448394269976581073732436702723591809912757265557276242362532008494541790471664577 : Int) * 1 * ((77 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G011082P06AtanDown ^ 2)) * q11EdgeS005G011082P06AtanH1)) = N3.frac (189217489446162025094659348179419746448394269976581073732436702723591809912757265557276242362532008494541790471664577) (((77 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (189217489446162025094659348179419746448394269976581073732436702723591809912757265557276242362532008494541790471664577 : Int) * ((77 * 2 ^ 380 : Nat) : Int) = (189217489446162025094659348179419746448394269976581073732436702723591809912757265557276242362532008494541790471664577 : Int) * ((77 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G011082P06AtanDown ^ 2)) * q11EdgeS005G011082P06AtanH1)) = q11EdgeS005G011082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G011082P06AtanDown ^ 2) 0 5 q11EdgeS005G011082P06AtanH1 q11EdgeS005G011082P06AtanH0 q11EdgeS005G011082P06AtanH1_exact hBridge33
theorem q11EdgeS005G011082P06AtanP0_exact : (q11EdgeS005G011082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G011082P06AtanP0 := by
  have hBridge1 : q11EdgeS005G011082P06AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G011082P06AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G011082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a63d4ab80aceae0a : q11EdgeS005G011082P06AtanP1 = N3.frac (485599397159131202025) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G011082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082P06AtanP1_exact : (q11EdgeS005G011082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G011082P06AtanP1 := by
  have hBridge1 : q11EdgeS005G011082P06AtanP1 = N3.frac (485599397159131202025) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_a63d4ab80aceae0a
  have hBridge2 : q11EdgeS005G011082P06AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G011082P06AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G011082P06AtanDown = N3.frac (22036319955) (274877906944) := by simp only [q11EdgeS005G011082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22036319955 : Int) * (22036319955 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (485599397159131202025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G011082P06AtanDown * q11EdgeS005G011082P06AtanDown) = N3.frac (485599397159131202025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082P06AtanDown ^ 2) = (q11EdgeS005G011082P06AtanDown * q11EdgeS005G011082P06AtanDown) := pow_two q11EdgeS005G011082P06AtanDown
  have hBridge10 : (q11EdgeS005G011082P06AtanDown ^ 2) = N3.frac (485599397159131202025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (485599397159131202025 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (485599397159131202025 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G011082P06AtanP0 * (q11EdgeS005G011082P06AtanDown ^ 2)) = N3.frac (485599397159131202025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (485599397159131202025 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (485599397159131202025 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G011082P06AtanP0 * (q11EdgeS005G011082P06AtanDown ^ 2)) = q11EdgeS005G011082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082P06AtanDown ^ 2) 0 q11EdgeS005G011082P06AtanP0 q11EdgeS005G011082P06AtanP1 q11EdgeS005G011082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f36d3606892424f5 : q11EdgeS005G011082P06AtanP2 = N3.frac (235806774521311640519773097307921364100625) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G011082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082P06AtanP2_exact : (q11EdgeS005G011082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G011082P06AtanP2 := by
  have hBridge1 : q11EdgeS005G011082P06AtanP2 = N3.frac (235806774521311640519773097307921364100625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_f36d3606892424f5
  have hBridge2 : q11EdgeS005G011082P06AtanP1 = N3.frac (485599397159131202025) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_a63d4ab80aceae0a
  have hBridge3 : q11EdgeS005G011082P06AtanDown = N3.frac (22036319955) (274877906944) := by simp only [q11EdgeS005G011082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22036319955 : Int) * (22036319955 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (485599397159131202025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G011082P06AtanDown * q11EdgeS005G011082P06AtanDown) = N3.frac (485599397159131202025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082P06AtanDown ^ 2) = (q11EdgeS005G011082P06AtanDown * q11EdgeS005G011082P06AtanDown) := pow_two q11EdgeS005G011082P06AtanDown
  have hBridge10 : (q11EdgeS005G011082P06AtanDown ^ 2) = N3.frac (485599397159131202025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (485599397159131202025 : Int) * (485599397159131202025 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (235806774521311640519773097307921364100625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G011082P06AtanP1 * (q11EdgeS005G011082P06AtanDown ^ 2)) = N3.frac (235806774521311640519773097307921364100625) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (235806774521311640519773097307921364100625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (235806774521311640519773097307921364100625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G011082P06AtanP1 * (q11EdgeS005G011082P06AtanDown ^ 2)) = q11EdgeS005G011082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082P06AtanDown ^ 2) 1 q11EdgeS005G011082P06AtanP1 q11EdgeS005G011082P06AtanP2 q11EdgeS005G011082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_04f076cc13b819dc : q11EdgeS005G011082P06AtanP3 = N3.frac (114507627553588111760697047965085126485547765546635139303765625) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G011082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082P06AtanP3_exact : (q11EdgeS005G011082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G011082P06AtanP3 := by
  have hBridge1 : q11EdgeS005G011082P06AtanP3 = N3.frac (114507627553588111760697047965085126485547765546635139303765625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_04f076cc13b819dc
  have hBridge2 : q11EdgeS005G011082P06AtanP2 = N3.frac (235806774521311640519773097307921364100625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_f36d3606892424f5
  have hBridge3 : q11EdgeS005G011082P06AtanDown = N3.frac (22036319955) (274877906944) := by simp only [q11EdgeS005G011082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22036319955 : Int) * (22036319955 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (485599397159131202025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G011082P06AtanDown * q11EdgeS005G011082P06AtanDown) = N3.frac (485599397159131202025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082P06AtanDown ^ 2) = (q11EdgeS005G011082P06AtanDown * q11EdgeS005G011082P06AtanDown) := pow_two q11EdgeS005G011082P06AtanDown
  have hBridge10 : (q11EdgeS005G011082P06AtanDown ^ 2) = N3.frac (485599397159131202025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (235806774521311640519773097307921364100625 : Int) * (485599397159131202025 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (114507627553588111760697047965085126485547765546635139303765625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G011082P06AtanP2 * (q11EdgeS005G011082P06AtanDown ^ 2)) = N3.frac (114507627553588111760697047965085126485547765546635139303765625) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (114507627553588111760697047965085126485547765546635139303765625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (114507627553588111760697047965085126485547765546635139303765625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G011082P06AtanP2 * (q11EdgeS005G011082P06AtanDown ^ 2)) = q11EdgeS005G011082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082P06AtanDown ^ 2) 2 q11EdgeS005G011082P06AtanP2 q11EdgeS005G011082P06AtanP3 q11EdgeS005G011082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_9473919241846067 : q11EdgeS005G011082P06AtanP4 = N3.frac (55604834910144708670996581117755174869603800573237778746908518240839670515125390625) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G011082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082P06AtanP4_exact : (q11EdgeS005G011082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G011082P06AtanP4 := by
  have hBridge1 : q11EdgeS005G011082P06AtanP4 = N3.frac (55604834910144708670996581117755174869603800573237778746908518240839670515125390625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_9473919241846067
  have hBridge2 : q11EdgeS005G011082P06AtanP3 = N3.frac (114507627553588111760697047965085126485547765546635139303765625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_04f076cc13b819dc
  have hBridge3 : q11EdgeS005G011082P06AtanDown = N3.frac (22036319955) (274877906944) := by simp only [q11EdgeS005G011082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22036319955 : Int) * (22036319955 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (485599397159131202025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G011082P06AtanDown * q11EdgeS005G011082P06AtanDown) = N3.frac (485599397159131202025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082P06AtanDown ^ 2) = (q11EdgeS005G011082P06AtanDown * q11EdgeS005G011082P06AtanDown) := pow_two q11EdgeS005G011082P06AtanDown
  have hBridge10 : (q11EdgeS005G011082P06AtanDown ^ 2) = N3.frac (485599397159131202025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (114507627553588111760697047965085126485547765546635139303765625 : Int) * (485599397159131202025 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (55604834910144708670996581117755174869603800573237778746908518240839670515125390625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G011082P06AtanP3 * (q11EdgeS005G011082P06AtanDown ^ 2)) = N3.frac (55604834910144708670996581117755174869603800573237778746908518240839670515125390625) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (55604834910144708670996581117755174869603800573237778746908518240839670515125390625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (55604834910144708670996581117755174869603800573237778746908518240839670515125390625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G011082P06AtanP3 * (q11EdgeS005G011082P06AtanDown ^ 2)) = q11EdgeS005G011082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082P06AtanDown ^ 2) 3 q11EdgeS005G011082P06AtanP3 q11EdgeS005G011082P06AtanP4 q11EdgeS005G011082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_a1377d67da20c0a5 : q11EdgeS005G011082P06AtanP5 = N3.frac (27001674311499283931029621537352625118242958233936645117845903850051795536200024281266307478753916015625) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G011082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082P06AtanP5_exact : (q11EdgeS005G011082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G011082P06AtanP5 := by
  have hBridge1 : q11EdgeS005G011082P06AtanP5 = N3.frac (27001674311499283931029621537352625118242958233936645117845903850051795536200024281266307478753916015625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_a1377d67da20c0a5
  have hBridge2 : q11EdgeS005G011082P06AtanP4 = N3.frac (55604834910144708670996581117755174869603800573237778746908518240839670515125390625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_9473919241846067
  have hBridge3 : q11EdgeS005G011082P06AtanDown = N3.frac (22036319955) (274877906944) := by simp only [q11EdgeS005G011082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22036319955 : Int) * (22036319955 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (485599397159131202025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G011082P06AtanDown * q11EdgeS005G011082P06AtanDown) = N3.frac (485599397159131202025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082P06AtanDown ^ 2) = (q11EdgeS005G011082P06AtanDown * q11EdgeS005G011082P06AtanDown) := pow_two q11EdgeS005G011082P06AtanDown
  have hBridge10 : (q11EdgeS005G011082P06AtanDown ^ 2) = N3.frac (485599397159131202025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (55604834910144708670996581117755174869603800573237778746908518240839670515125390625 : Int) * (485599397159131202025 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (27001674311499283931029621537352625118242958233936645117845903850051795536200024281266307478753916015625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G011082P06AtanP4 * (q11EdgeS005G011082P06AtanDown ^ 2)) = N3.frac (27001674311499283931029621537352625118242958233936645117845903850051795536200024281266307478753916015625) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (27001674311499283931029621537352625118242958233936645117845903850051795536200024281266307478753916015625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (27001674311499283931029621537352625118242958233936645117845903850051795536200024281266307478753916015625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G011082P06AtanP4 * (q11EdgeS005G011082P06AtanDown ^ 2)) = q11EdgeS005G011082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082P06AtanDown ^ 2) 4 q11EdgeS005G011082P06AtanP4 q11EdgeS005G011082P06AtanP5 q11EdgeS005G011082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_590453af6f92ca09 : q11EdgeS005G011082P06AtanP6 = N3.frac (13111996767951251332716219139548158604905585889251029505187174333803796789527341044553316572811586126803500382867304931640625) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS005G011082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082P06AtanP6_exact : (q11EdgeS005G011082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G011082P06AtanP6 := by
  have hBridge1 : q11EdgeS005G011082P06AtanP6 = N3.frac (13111996767951251332716219139548158604905585889251029505187174333803796789527341044553316572811586126803500382867304931640625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_590453af6f92ca09
  have hBridge2 : q11EdgeS005G011082P06AtanP5 = N3.frac (27001674311499283931029621537352625118242958233936645117845903850051795536200024281266307478753916015625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_a1377d67da20c0a5
  have hBridge3 : q11EdgeS005G011082P06AtanDown = N3.frac (22036319955) (274877906944) := by simp only [q11EdgeS005G011082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22036319955 : Int) * (22036319955 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (485599397159131202025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G011082P06AtanDown * q11EdgeS005G011082P06AtanDown) = N3.frac (485599397159131202025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082P06AtanDown ^ 2) = (q11EdgeS005G011082P06AtanDown * q11EdgeS005G011082P06AtanDown) := pow_two q11EdgeS005G011082P06AtanDown
  have hBridge10 : (q11EdgeS005G011082P06AtanDown ^ 2) = N3.frac (485599397159131202025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (27001674311499283931029621537352625118242958233936645117845903850051795536200024281266307478753916015625 : Int) * (485599397159131202025 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (13111996767951251332716219139548158604905585889251029505187174333803796789527341044553316572811586126803500382867304931640625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G011082P06AtanP5 * (q11EdgeS005G011082P06AtanDown ^ 2)) = N3.frac (13111996767951251332716219139548158604905585889251029505187174333803796789527341044553316572811586126803500382867304931640625) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13111996767951251332716219139548158604905585889251029505187174333803796789527341044553316572811586126803500382867304931640625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (13111996767951251332716219139548158604905585889251029505187174333803796789527341044553316572811586126803500382867304931640625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G011082P06AtanP5 * (q11EdgeS005G011082P06AtanDown ^ 2)) = q11EdgeS005G011082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082P06AtanDown ^ 2) 5 q11EdgeS005G011082P06AtanP5 q11EdgeS005G011082P06AtanP6 q11EdgeS005G011082P06AtanP5_exact hBridge19
def q11EdgeS005G011082P06AtanSeries : QI := ⟨((315050385855886556040860948065232573085145583312069217606909364725541595553728070781931367099785774875665398530307761522307989125609247478908710321885 : Rat) / (77 * 2 ^ 494)), ((315050385859471840103730332279420286551470227704644032465620793465666423508020294880176512469567524361450860115663235943777594054734510308134425690403 : Rat) / (77 * 2 ^ 494))⟩
def q11EdgeS005G011082P06AtanShifted : QI := ⟨((315050385855886556040860948065232573085145583312069217606909364725541595553728070781931367099785774875665398530307761522307989125609247478908710321885 : Rat) / (77 * 2 ^ 494)), ((315050385859471840103730332279420286551470227704644032465620793465666423508020294880176512469567524361450860115663235943777594054734510308134425690403 : Rat) / (77 * 2 ^ 494))⟩
def q11EdgeS005G011082P06AtanPositive : QI := ⟨((315050385855886556040860948065232573085145583312069217606909364725541595553728070781931367099785774875665398530307761522307989125609247478908710321885 : Rat) / (77 * 2 ^ 494)), ((315050385859471840103730332279420286551470227704644032465620793465666423508020294880176512469567524361450860115663235943777594054734510308134425690403 : Rat) / (77 * 2 ^ 494))⟩
def q11EdgeS005G011082P06AtanValue : QI := ⟨((-43978586179 : Rat) / 549755813888), ((-21989293089 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_f9395312041e5527 : q11EdgeS005G011082P06AtanSeries.lo = N3.frac (315050385855886556040860948065232573085145583312069217606909364725541595553728070781931367099785774875665398530307761522307989125609247478908710321885) (((77 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G011082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a0acf1f44252ce13 : q11EdgeS005G011082P06AtanSeries.hi = N3.frac (315050385859471840103730332279420286551470227704644032465620793465666423508020294880176512469567524361450860115663235943777594054734510308134425690403) (((77 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G011082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082P06AtanSeries_exact : atser q11EdgeS005G011082P06AtanRatio = q11EdgeS005G011082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G011082P06AtanRatio q11EdgeS005G011082P06AtanDown q11EdgeS005G011082P06AtanUp q11EdgeS005G011082P06AtanH0 q11EdgeS005G011082P06AtanP6 q11EdgeS005G011082P06AtanSeries
    q11EdgeS005G011082P06AtanDown_exact q11EdgeS005G011082P06AtanUp_exact q11EdgeS005G011082P06AtanH0_exact q11EdgeS005G011082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G011082P06AtanDown = N3.frac (22036319955) (274877906944) := by simp only [q11EdgeS005G011082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G011082P06AtanUp = N3.frac (88145279821) (1099511627776) := by simp only [q11EdgeS005G011082P06AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G011082P06AtanH0 = N3.frac (189217489446162025094659348179419746448394269976581073732436702723591809912757265557276242362532008494541790471664577) (((77 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_102847ff00422a07
  have hBridge7 : q11EdgeS005G011082P06AtanP6 = N3.frac (13111996767951251332716219139548158604905585889251029505187174333803796789527341044553316572811586126803500382867304931640625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_590453af6f92ca09
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 274877906944 ≤ (22036319955 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G011082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((77 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (22036319955 : Int) * (189217489446162025094659348179419746448394269976581073732436702723591809912757265557276242362532008494541790471664577 : Int) * (((77 * 2 ^ 418 : Nat) : Int) : Int) = (4169657138517462131756652558213440278981791029192590897765421243002289050055059740071040655020880443114500765952170980211734035 : Int) * 274877906944 * ((77 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G011082P06AtanDown * q11EdgeS005G011082P06AtanH0) = N3.frac (4169657138517462131756652558213440278981791029192590897765421243002289050055059740071040655020880443114500765952170980211734035) (((77 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (22036319955 : Int) * (13111996767951251332716219139548158604905585889251029505187174333803796789527341044553316572811586126803500382867304931640625 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (288940156027499664210354764176978017148785923222268881489449905782064438247826280478180794054880165821281135850828931782182215576171875 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G011082P06AtanDown * q11EdgeS005G011082P06AtanP6) = N3.frac (288940156027499664210354764176978017148785923222268881489449905782064438247826280478180794054880165821281135850828931782182215576171875) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (288940156027499664210354764176978017148785923222268881489449905782064438247826280478180794054880165821281135850828931782182215576171875 : Int) * 1 * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (22226165848269204939258058782844462857598917170943760114573069675543418326755867729090830311913858909329318142371456290937093505859375 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G011082P06AtanDown * q11EdgeS005G011082P06AtanP6) / (13 : Rat)) = N3.frac (22226165848269204939258058782844462857598917170943760114573069675543418326755867729090830311913858909329318142371456290937093505859375) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((77 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : ((4169657138517462131756652558213440278981791029192590897765421243002289050055059740071040655020880443114500765952170980211734035 : Int) * ((1 * 2 ^ 494 : Nat) : Int) - (22226165848269204939258058782844462857598917170943760114573069675543418326755867729090830311913858909329318142371456290937093505859375 : Int) * ((77 * 2 ^ 418 : Nat) : Int)) * (((77 * 2 ^ 494 : Nat) : Int) : Int) = (315050385855886556040860948065232573085145583312069217606909364725541595553728070781931367099785774875665398530307761522307989125609247478908710321885 : Int) * ((77 * 2 ^ 418 : Nat) : Int) * ((1 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G011082P06AtanDown * q11EdgeS005G011082P06AtanH0) - ((q11EdgeS005G011082P06AtanDown * q11EdgeS005G011082P06AtanP6) / (13 : Rat))) = N3.frac (315050385855886556040860948065232573085145583312069217606909364725541595553728070781931367099785774875665398530307761522307989125609247478908710321885) (((77 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((77 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt37 : ((4169657138517462131756652558213440278981791029192590897765421243002289050055059740071040655020880443114500765952170980211734035 : Int) * ((1 * 2 ^ 494 : Nat) : Int) + (22226165848269204939258058782844462857598917170943760114573069675543418326755867729090830311913858909329318142371456290937093505859375 : Int) * ((77 * 2 ^ 418 : Nat) : Int)) * (((77 * 2 ^ 494 : Nat) : Int) : Int) = (315050385855889978870401581522793218826198141359349287840153690064599239806458104468353687503416054863533433264579798237301914329878051791308612665635 : Int) * ((77 * 2 ^ 418 : Nat) : Int) * ((1 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G011082P06AtanDown * q11EdgeS005G011082P06AtanH0) + ((q11EdgeS005G011082P06AtanDown * q11EdgeS005G011082P06AtanP6) / (13 : Rat))) = N3.frac (315050385855889978870401581522793218826198141359349287840153690064599239806458104468353687503416054863533433264579798237301914329878051791308612665635) (((77 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((88145279821 : Int) * 274877906944 - (22036319955 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge43 : (q11EdgeS005G011082P06AtanUp - q11EdgeS005G011082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((77 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((77 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt47 : ((315050385855889978870401581522793218826198141359349287840153690064599239806458104468353687503416054863533433264579798237301914329878051791308612665635 : Int) * 1099511627776 + (1 : Int) * ((77 * 2 ^ 494 : Nat) : Int)) * (((77 * 2 ^ 494 : Nat) : Int) : Int) = (315050385859471840103730332279420286551470227704644032465620793465666423508020294880176512469567524361450860115663235943777594054734510308134425690403 : Int) * ((77 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G011082P06AtanDown * q11EdgeS005G011082P06AtanH0) + ((q11EdgeS005G011082P06AtanDown * q11EdgeS005G011082P06AtanP6) / (13 : Rat))) + (q11EdgeS005G011082P06AtanUp - q11EdgeS005G011082P06AtanDown)) = N3.frac (315050385859471840103730332279420286551470227704644032465620793465666423508020294880176512469567524361450860115663235943777594054734510308134425690403) (((77 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G011082P06AtanSeries.lo = N3.frac (315050385855886556040860948065232573085145583312069217606909364725541595553728070781931367099785774875665398530307761522307989125609247478908710321885) (((77 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f9395312041e5527
  have hBridge52 : q11EdgeS005G011082P06AtanSeries.hi = N3.frac (315050385859471840103730332279420286551470227704644032465620793465666423508020294880176512469567524361450860115663235943777594054734510308134425690403) (((77 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a0acf1f44252ce13
  have hInt53 : (((77 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt54 : (((77 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt55 : (315050385855886556040860948065232573085145583312069217606909364725541595553728070781931367099785774875665398530307761522307989125609247478908710321885 : Int) * ((77 * 2 ^ 494 : Nat) : Int) = (315050385855886556040860948065232573085145583312069217606909364725541595553728070781931367099785774875665398530307761522307989125609247478908710321885 : Int) * ((77 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G011082P06AtanDown * q11EdgeS005G011082P06AtanH0) - ((q11EdgeS005G011082P06AtanDown * q11EdgeS005G011082P06AtanP6) / (13 : Rat))) = q11EdgeS005G011082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((77 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt58 : (((77 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt59 : (315050385859471840103730332279420286551470227704644032465620793465666423508020294880176512469567524361450860115663235943777594054734510308134425690403 : Int) * ((77 * 2 ^ 494 : Nat) : Int) = (315050385859471840103730332279420286551470227704644032465620793465666423508020294880176512469567524361450860115663235943777594054734510308134425690403 : Int) * ((77 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G011082P06AtanDown * q11EdgeS005G011082P06AtanH0) + ((q11EdgeS005G011082P06AtanDown * q11EdgeS005G011082P06AtanP6) / (13 : Rat))) + (q11EdgeS005G011082P06AtanUp - q11EdgeS005G011082P06AtanDown)) = q11EdgeS005G011082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_0bc7f59e1d91160a : q11EdgeS005G011082P06AtanShifted.lo = N3.frac (315050385855886556040860948065232573085145583312069217606909364725541595553728070781931367099785774875665398530307761522307989125609247478908710321885) (((77 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G011082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4698a530f736552c : q11EdgeS005G011082P06AtanShifted.hi = N3.frac (315050385859471840103730332279420286551470227704644032465620793465666423508020294880176512469567524361450860115663235943777594054734510308134425690403) (((77 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G011082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082P06AtanShifted_exact : atanS q11EdgeS005G011082P06AtanReduced = q11EdgeS005G011082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G011082P06AtanReduced q11EdgeS005G011082P06AtanRatio q11EdgeS005G011082P06AtanIndex q11EdgeS005G011082P06AtanSeries q11EdgeS005G011082P06AtanShifted
    q11EdgeS005G011082P06AtanIndex_exact q11EdgeS005G011082P06AtanRatio_exact q11EdgeS005G011082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G011082P06AtanSeries.lo = N3.frac (315050385855886556040860948065232573085145583312069217606909364725541595553728070781931367099785774875665398530307761522307989125609247478908710321885) (((77 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f9395312041e5527
  have hBridge5 : q11EdgeS005G011082P06AtanSeries.hi = N3.frac (315050385859471840103730332279420286551470227704644032465620793465666423508020294880176512469567524361450860115663235943777594054734510308134425690403) (((77 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a0acf1f44252ce13
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (((77 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt8 : (((77 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt9 : ((0 : Int) * ((77 * 2 ^ 494 : Nat) : Int) + (315050385855886556040860948065232573085145583312069217606909364725541595553728070781931367099785774875665398530307761522307989125609247478908710321885 : Int) * 1) * (((77 * 2 ^ 494 : Nat) : Int) : Int) = (315050385855886556040860948065232573085145583312069217606909364725541595553728070781931367099785774875665398530307761522307989125609247478908710321885 : Int) * 1 * ((77 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS005G011082P06AtanSeries.lo) = N3.frac (315050385855886556040860948065232573085145583312069217606909364725541595553728070781931367099785774875665398530307761522307989125609247478908710321885) (((77 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((77 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt13 : (((77 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : ((0 : Int) * ((77 * 2 ^ 494 : Nat) : Int) + (315050385859471840103730332279420286551470227704644032465620793465666423508020294880176512469567524361450860115663235943777594054734510308134425690403 : Int) * 1) * (((77 * 2 ^ 494 : Nat) : Int) : Int) = (315050385859471840103730332279420286551470227704644032465620793465666423508020294880176512469567524361450860115663235943777594054734510308134425690403 : Int) * 1 * ((77 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS005G011082P06AtanSeries.hi) = N3.frac (315050385859471840103730332279420286551470227704644032465620793465666423508020294880176512469567524361450860115663235943777594054734510308134425690403) (((77 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS005G011082P06AtanShifted.lo = N3.frac (315050385855886556040860948065232573085145583312069217606909364725541595553728070781931367099785774875665398530307761522307989125609247478908710321885) (((77 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0bc7f59e1d91160a
  have hBridge17 : q11EdgeS005G011082P06AtanShifted.hi = N3.frac (315050385859471840103730332279420286551470227704644032465620793465666423508020294880176512469567524361450860115663235943777594054734510308134425690403) (((77 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4698a530f736552c
  have hInt18 : (((77 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt19 : (((77 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt20 : (315050385855886556040860948065232573085145583312069217606909364725541595553728070781931367099785774875665398530307761522307989125609247478908710321885 : Int) * ((77 * 2 ^ 494 : Nat) : Int) = (315050385855886556040860948065232573085145583312069217606909364725541595553728070781931367099785774875665398530307761522307989125609247478908710321885 : Int) * ((77 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS005G011082P06AtanSeries.lo) = q11EdgeS005G011082P06AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((77 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (((77 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt24 : (315050385859471840103730332279420286551470227704644032465620793465666423508020294880176512469567524361450860115663235943777594054734510308134425690403 : Int) * ((77 * 2 ^ 494 : Nat) : Int) = (315050385859471840103730332279420286551470227704644032465620793465666423508020294880176512469567524361450860115663235943777594054734510308134425690403 : Int) * ((77 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS005G011082P06AtanSeries.hi) = q11EdgeS005G011082P06AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS005G011082P06AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_a4fce5fe3e6c12eb : q11EdgeS005G011082P06AtanPositive.lo = N3.frac (315050385855886556040860948065232573085145583312069217606909364725541595553728070781931367099785774875665398530307761522307989125609247478908710321885) (((77 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G011082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c7ea0eacee924689 : q11EdgeS005G011082P06AtanPositive.hi = N3.frac (315050385859471840103730332279420286551470227704644032465620793465666423508020294880176512469567524361450860115663235943777594054734510308134425690403) (((77 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G011082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082P06AtanPositive_exact : atanP q11EdgeS005G011082P06AtanMagnitude = q11EdgeS005G011082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G011082P06AtanMagnitude q11EdgeS005G011082P06AtanReduced q11EdgeS005G011082P06AtanShifted q11EdgeS005G011082P06AtanPositive
    q11EdgeS005G011082P06AtanReduced_exact q11EdgeS005G011082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G011082P06AtanMagnitude = N3.frac (68181864059886875151) (850490831612500000000) := by simp only [q11EdgeS005G011082P06AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (850490831612500000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (68181864059886875151 : Int) * 1 ≤ (1 : Int) * 850490831612500000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G011082P06AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G011082P06AtanShifted.lo = N3.frac (315050385855886556040860948065232573085145583312069217606909364725541595553728070781931367099785774875665398530307761522307989125609247478908710321885) (((77 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0bc7f59e1d91160a
  have hBridge10 : q11EdgeS005G011082P06AtanShifted.hi = N3.frac (315050385859471840103730332279420286551470227704644032465620793465666423508020294880176512469567524361450860115663235943777594054734510308134425690403) (((77 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4698a530f736552c
  have hBridge11 : q11EdgeS005G011082P06AtanPositive.lo = N3.frac (315050385855886556040860948065232573085145583312069217606909364725541595553728070781931367099785774875665398530307761522307989125609247478908710321885) (((77 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a4fce5fe3e6c12eb
  have hBridge12 : q11EdgeS005G011082P06AtanPositive.hi = N3.frac (315050385859471840103730332279420286551470227704644032465620793465666423508020294880176512469567524361450860115663235943777594054734510308134425690403) (((77 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c7ea0eacee924689
  have hInt13 : (((77 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (315050385855886556040860948065232573085145583312069217606909364725541595553728070781931367099785774875665398530307761522307989125609247478908710321885 : Int) * ((77 * 2 ^ 494 : Nat) : Int) = (315050385855886556040860948065232573085145583312069217606909364725541595553728070781931367099785774875665398530307761522307989125609247478908710321885 : Int) * ((77 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G011082P06AtanShifted.lo = q11EdgeS005G011082P06AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((77 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt18 : (((77 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt19 : (315050385859471840103730332279420286551470227704644032465620793465666423508020294880176512469567524361450860115663235943777594054734510308134425690403 : Int) * ((77 * 2 ^ 494 : Nat) : Int) = (315050385859471840103730332279420286551470227704644032465620793465666423508020294880176512469567524361450860115663235943777594054734510308134425690403 : Int) * ((77 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G011082P06AtanShifted.hi = q11EdgeS005G011082P06AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G011082P06AtanValue_exact : atanI q11EdgeS005G011082P06AtanArgument = q11EdgeS005G011082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G011082P06AtanArgument q11EdgeS005G011082P06AtanMagnitude q11EdgeS005G011082P06AtanPositive q11EdgeS005G011082P06AtanValue
    q11EdgeS005G011082P06AtanMagnitude_exact q11EdgeS005G011082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G011082P06AtanArgument = N3.frac (-68181864059886875151) (850490831612500000000) := by simp only [q11EdgeS005G011082P06AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (850490831612500000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-68181864059886875151 : Int) * 1 < (0 : Int) * 850490831612500000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G011082P06AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G011082P06AtanPositive.lo = N3.frac (315050385855886556040860948065232573085145583312069217606909364725541595553728070781931367099785774875665398530307761522307989125609247478908710321885) (((77 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a4fce5fe3e6c12eb
  have hBridge10 : q11EdgeS005G011082P06AtanPositive.hi = N3.frac (315050385859471840103730332279420286551470227704644032465620793465666423508020294880176512469567524361450860115663235943777594054734510308134425690403) (((77 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c7ea0eacee924689
  have hBridge11 : (-q11EdgeS005G011082P06AtanPositive.hi) = N3.frac (-315050385859471840103730332279420286551470227704644032465620793465666423508020294880176512469567524361450860115663235943777594054734510308134425690403) (((77 * 2 ^ 494 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (315050385859471840103730332279420286551470227704644032465620793465666423508020294880176512469567524361450860115663235943777594054734510308134425690403) (((77 * 2 ^ 494 : Nat) : Int)))
  have hInt12 : 0 < ((77 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 77 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt13 : (-87957172358 : Int) * ((77 * 2 ^ 494 : Nat) : Int) ≤ (-315050385859471840103730332279420286551470227704644032465620793465666423508020294880176512469567524361450860115663235943777594054734510308134425690403 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3148500225628043135795926175965161289599387421486925557383112938384080910661155342038700087854206187344771217199514310048240163502379953163286993698816 rfl
  have hInt14 : (-315050385859471840103730332279420286551470227704644032465620793465666423508020294880176512469567524361450860115663235943777594054734510308134425690403 : Int) * 1099511627776 < ((-87957172358 : Int)+1) * ((77 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 789797849497002551563692678030543940411260040158636767463971988856580063138218731805234241975397251727389324641456400384724348279388410353998891057151 rfl
  have hBridge15 : (rdn (-q11EdgeS005G011082P06AtanPositive.hi)) = N3.frac (-87957172358) 1099511627776 := root129_rdn_cert (-87957172358 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G011082P06AtanPositive.lo) = N3.frac (-315050385855886556040860948065232573085145583312069217606909364725541595553728070781931367099785774875665398530307761522307989125609247478908710321885) (((77 * 2 ^ 494 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (315050385855886556040860948065232573085145583312069217606909364725541595553728070781931367099785774875665398530307761522307989125609247478908710321885) (((77 * 2 ^ 494 : Nat) : Int)))
  have hInt17 : 0 < ((77 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 77 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt18 : ((-87957172356 : Int)-1) * ((77 * 2 ^ 494 : Nat) : Int) < (-315050385855886556040860948065232573085145583312069217606909364725541595553728070781931367099785774875665398530307761522307989125609247478908710321885 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3152263666507864807052598788947541175733025413004997700445306480599211381102674798813246576997626589902325920101320797345426496886405000203286993698815 rfl
  have hInt19 : (-315050385855886556040860948065232573085145583312069217606909364725541595553728070781931367099785774875665398530307761522307989125609247478908710321885 : Int) * 1099511627776 ≤ (-87957172356 : Int) * ((77 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 786034408617180880307020065048164054277622048640564624401778446641449592696699275030687752831976849169834621739649913087538014895363363313998891057152 rfl
  have hBridge20 : (rup (-q11EdgeS005G011082P06AtanPositive.lo)) = N3.frac (-87957172356) 1099511627776 := root129_rup_cert (-87957172356 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G011082P06AtanValue.lo = N3.frac (-43978586179) (549755813888) := by simp only [q11EdgeS005G011082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G011082P06AtanValue.hi = N3.frac (-21989293089) (274877906944) := by simp only [q11EdgeS005G011082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-87957172358 : Int) * 549755813888 = (-43978586179 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G011082P06AtanPositive.hi)) = q11EdgeS005G011082P06AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-87957172356 : Int) * 274877906944 = (-21989293089 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G011082P06AtanPositive.lo)) = q11EdgeS005G011082P06AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G011082P06 : EV := ⟨⟨((-12096129249 : Rat) / 1099511627776), ((-12096129245 : Rat) / 1099511627776)⟩, ⟨((68046561949 : Rat) / 549755813888), ((68046561951 : Rat) / 549755813888)⟩, ⟨((-43978586179 : Rat) / 549755813888), ((-21989293089 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS005G011082P06AtU_exact : edge q11EdgeS005G011082P06U q11EdgeS005G011082Y = q11EdgeS005G011082P06 := by
  refine q11Edge082_exact q11EdgeS005G011082P06U q11EdgeS005G011082Y q11EdgeS005G011082P06LogArgument q11EdgeS005G011082P06AtanArgument q11EdgeS005G011082P06LogValue q11EdgeS005G011082P06AtanValue q11EdgeS005G011082P06
    q11EdgeS005G011082P06LogArgument_exact q11EdgeS005G011082P06AtanArgument_exact q11EdgeS005G011082P06LogValue_exact q11EdgeS005G011082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G011082P06U = N3.frac (-68181864059886875151) (753885727751597005000) := by simp only [q11EdgeS005G011082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (753885727751597005000 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-68181864059886875151 : Int) * 1 < (0 : Int) * 753885727751597005000 := by decide +kernel
  have hBridge19 : q11EdgeS005G011082P06U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (150777145550319401 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 150777145550319401 ≤ (170098166322500000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G011082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G011082P06LogValue.lo = N3.frac (68046561949) (274877906944) := by simp only [q11EdgeS005G011082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G011082P06LogValue.hi = N3.frac (68046561951) (274877906944) := by simp only [q11EdgeS005G011082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (68046561949 : Int) * (549755813888 : Int) = (68046561949 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082P06LogValue.lo) = N3.frac (68046561949) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (68046561951 : Int) * (549755813888 : Int) = (68046561951 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082P06LogValue.hi) = N3.frac (68046561951) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G011082P06AtanValue.lo = N3.frac (-43978586179) (549755813888) := by simp only [q11EdgeS005G011082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G011082P06AtanValue.hi = N3.frac (-21989293089) (274877906944) := by simp only [q11EdgeS005G011082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((68046561951 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-481709251937 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082P06LogValue.hi) - (1 : Rat)) = N3.frac (-481709251937) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (753885727751597005000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (414453061838626399775558205440000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-68181864059886875151 : Int) * (-481709251937 : Int) * (414453061838626399775558205440000 : Int) = (32843834731958332397832723917487 : Int) * 753885727751597005000 * 549755813888 := by decide +kernel
  have hBridge47 : (q11EdgeS005G011082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082P06LogValue.hi) - (1 : Rat))) = N3.frac (32843834731958332397832723917487) (414453061838626399775558205440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (150777145550319401 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (2590331636491414998597238784 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (170098166322500000 : Int) * (-43978586179 : Int) * (2590331636491414998597238784 : Int) = (-233771152078248179897734375 : Int) * 150777145550319401 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G011082Y * q11EdgeS005G011082P06AtanValue.lo) = N3.frac (-233771152078248179897734375) (2590331636491414998597238784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (414453061838626399775558205440000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2590331636491414998597238784 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (414453061838626399775558205440000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((32843834731958332397832723917487 : Int) * 2590331636491414998597238784 + (-233771152078248179897734375 : Int) * 414453061838626399775558205440000) * (414453061838626399775558205440000 : Int) = (-4559549600561376385804776082513 : Int) * 414453061838626399775558205440000 * 2590331636491414998597238784 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G011082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS005G011082Y * q11EdgeS005G011082P06AtanValue.lo)) = N3.frac (-4559549600561376385804776082513) (414453061838626399775558205440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((68046561949 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-481709251939 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082P06LogValue.lo) - (1 : Rat)) = N3.frac (-481709251939) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (753885727751597005000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (414453061838626399775558205440000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-68181864059886875151 : Int) * (-481709251939 : Int) * (414453061838626399775558205440000 : Int) = (32843834732094696125952497667789 : Int) * 753885727751597005000 * 549755813888 := by decide +kernel
  have hBridge67 : (q11EdgeS005G011082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082P06LogValue.lo) - (1 : Rat))) = N3.frac (32843834732094696125952497667789) (414453061838626399775558205440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (150777145550319401 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (1295165818245707499298619392 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (170098166322500000 : Int) * (-21989293089 : Int) * (1295165818245707499298619392 : Int) = (-116885576036466306100078125 : Int) * 150777145550319401 * 274877906944 := by decide +kernel
  have hBridge72 : (q11EdgeS005G011082Y * q11EdgeS005G011082P06AtanValue.hi) = N3.frac (-116885576036466306100078125) (1295165818245707499298619392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (414453061838626399775558205440000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1295165818245707499298619392 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (414453061838626399775558205440000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((32843834732094696125952497667789 : Int) * 1295165818245707499298619392 + (-116885576036466306100078125 : Int) * 414453061838626399775558205440000) * (414453061838626399775558205440000 : Int) = (-4559549599574521826072502332211 : Int) * 414453061838626399775558205440000 * 1295165818245707499298619392 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G011082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS005G011082Y * q11EdgeS005G011082P06AtanValue.hi)) = N3.frac (-4559549599574521826072502332211) (414453061838626399775558205440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (414453061838626399775558205440000 : Nat) := by decide +kernel
  have hInt79 : (-12096129249 : Int) * 414453061838626399775558205440000 ≤ (-4559549600561376385804776082513 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-4559549600561376385804776082513 : Int) * 1099511627776 < ((-12096129249 : Int)+1) * 414453061838626399775558205440000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G011082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS005G011082Y * q11EdgeS005G011082P06AtanValue.lo))) = N3.frac (-12096129249) 1099511627776 := root129_rdn_cert (-12096129249 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (414453061838626399775558205440000 : Nat) := by decide +kernel
  have hInt83 : ((-12096129245 : Int)-1) * 414453061838626399775558205440000 < (-4559549599574521826072502332211 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-4559549599574521826072502332211 : Int) * 1099511627776 ≤ (-12096129245 : Int) * 414453061838626399775558205440000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G011082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS005G011082Y * q11EdgeS005G011082P06AtanValue.hi))) = N3.frac (-12096129245) 1099511627776 := root129_rup_cert (-12096129245 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G011082P06.g.lo = N3.frac (-12096129249) (1099511627776) := by simp only [q11EdgeS005G011082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-12096129249 : Int) * 1099511627776 = (-12096129249 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G011082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS005G011082Y * q11EdgeS005G011082P06AtanValue.lo))) = q11EdgeS005G011082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G011082P06.g.hi = N3.frac (-12096129245) (1099511627776) := by simp only [q11EdgeS005G011082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-12096129245 : Int) * 1099511627776 = (-12096129245 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G011082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS005G011082Y * q11EdgeS005G011082P06AtanValue.hi))) = q11EdgeS005G011082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G011082P06.l.lo = N3.frac (68046561949) (549755813888) := by simp only [q11EdgeS005G011082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (68046561949 : Int) * 549755813888 = (68046561949 : Int) * 549755813888 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082P06LogValue.lo) = q11EdgeS005G011082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G011082P06.l.hi = N3.frac (68046561951) (549755813888) := by simp only [q11EdgeS005G011082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (68046561951 : Int) * 549755813888 = (68046561951 : Int) * 549755813888 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082P06LogValue.hi) = q11EdgeS005G011082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G011082P06.a.lo = N3.frac (-43978586179) (549755813888) := by simp only [q11EdgeS005G011082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-43978586179 : Int) * 549755813888 = (-43978586179 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G011082P06AtanValue.lo = q11EdgeS005G011082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G011082P06.a.hi = N3.frac (-21989293089) (274877906944) := by simp only [q11EdgeS005G011082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-21989293089 : Int) * 274877906944 = (-21989293089 : Int) * 274877906944 := by decide +kernel
  have hBridge115 : q11EdgeS005G011082P06AtanValue.hi = q11EdgeS005G011082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G011082P06_exact : edge (q11EdgeS005G011082X - pinnedEdge 6) q11EdgeS005G011082Y = q11EdgeS005G011082P06 := by
  rw [q11EdgeS005G011082P06U_exact]
  exact q11EdgeS005G011082P06AtU_exact

end Li2Lean.P0.Q11Data
end
