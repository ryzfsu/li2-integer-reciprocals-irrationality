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

def q11EdgeS005G011082P08U : Rat := ((-256653295997786126401 : Rat) / 753885727751597005000)
def q11EdgeS005G011082P08LogArgument : Rat := ((789205569003449049437939686628312349212801 : Rat) / 568343690507555038615793327924970025000000)
def q11EdgeS005G011082P08AtanArgument : Rat := ((-256653295997786126401 : Rat) / 850490831612500000000)
theorem q11EdgeS005G011082P08U_exact : q11EdgeS005G011082X - pinnedEdge 8 = q11EdgeS005G011082P08U := by
  have hBridge1 : q11EdgeS005G011082X = N3.frac (685703863691710129849) (753885727751597005000) := by simp only [q11EdgeS005G011082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (753885727751597005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (753885727751597005000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((685703863691710129849 : Int) * 32 - (40 : Int) * 753885727751597005000) * (753885727751597005000 : Int) = (-256653295997786126401 : Int) * 753885727751597005000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G011082X - pinnedEdge 8) = N3.frac (-256653295997786126401) (753885727751597005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G011082P08U = N3.frac (-256653295997786126401) (753885727751597005000) := by simp only [q11EdgeS005G011082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (753885727751597005000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (753885727751597005000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-256653295997786126401 : Int) * 753885727751597005000 = (-256653295997786126401 : Int) * 753885727751597005000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G011082X - pinnedEdge 8) = q11EdgeS005G011082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G011082P08LogArgument_exact : q11EdgeS005G011082P08U ^ 2 + q11EdgeS005G011082Y ^ 2 = q11EdgeS005G011082P08LogArgument := by
  have hBridge1 : q11EdgeS005G011082P08U = N3.frac (-256653295997786126401) (753885727751597005000) := by simp only [q11EdgeS005G011082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (753885727751597005000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (753885727751597005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (568343690507555038615793327924970025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-256653295997786126401 : Int) * (-256653295997786126401 : Int) * (568343690507555038615793327924970025000000 : Int) = (65870914346527220087783436628312349212801 : Int) * 753885727751597005000 * 753885727751597005000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G011082P08U * q11EdgeS005G011082P08U) = N3.frac (65870914346527220087783436628312349212801) (568343690507555038615793327924970025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082P08U ^ 2) = (q11EdgeS005G011082P08U * q11EdgeS005G011082P08U) := pow_two q11EdgeS005G011082P08U
  have hBridge8 : (q11EdgeS005G011082P08U ^ 2) = N3.frac (65870914346527220087783436628312349212801) (568343690507555038615793327924970025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((65870914346527220087783436628312349212801 : Int) * 22733747620302201544631733116998801 + (28933386186276873174006250000000000 : Int) * 568343690507555038615793327924970025000000) * (568343690507555038615793327924970025000000 : Int) = (789205569003449049437939686628312349212801 : Int) * 568343690507555038615793327924970025000000 * 22733747620302201544631733116998801 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G011082P08U ^ 2) + (q11EdgeS005G011082Y ^ 2)) = N3.frac (789205569003449049437939686628312349212801) (568343690507555038615793327924970025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G011082P08LogArgument = N3.frac (789205569003449049437939686628312349212801) (568343690507555038615793327924970025000000) := by simp only [q11EdgeS005G011082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (568343690507555038615793327924970025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (568343690507555038615793327924970025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (789205569003449049437939686628312349212801 : Int) * 568343690507555038615793327924970025000000 = (789205569003449049437939686628312349212801 : Int) * 568343690507555038615793327924970025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G011082P08U ^ 2) + (q11EdgeS005G011082Y ^ 2)) = q11EdgeS005G011082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G011082P08AtanArgument_exact : q11EdgeS005G011082P08U / q11EdgeS005G011082Y = q11EdgeS005G011082P08AtanArgument := by
  have hBridge1 : q11EdgeS005G011082P08U = N3.frac (-256653295997786126401) (753885727751597005000) := by simp only [q11EdgeS005G011082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G011082Y = N3.frac (170098166322500000) (150777145550319401) := by simp only [q11EdgeS005G011082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (753885727751597005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (150777145550319401 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (850490831612500000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (170098166322500000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-256653295997786126401 : Int) * 150777145550319401 * (850490831612500000000 : Int) = (-256653295997786126401 : Int) * 753885727751597005000 * (170098166322500000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G011082P08U / q11EdgeS005G011082Y) = N3.frac (-256653295997786126401) (850490831612500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G011082P08AtanArgument = N3.frac (-256653295997786126401) (850490831612500000000) := by simp only [q11EdgeS005G011082P08AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (850490831612500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (850490831612500000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-256653295997786126401 : Int) * 850490831612500000000 = (-256653295997786126401 : Int) * 850490831612500000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G011082P08U / q11EdgeS005G011082Y) = q11EdgeS005G011082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G011082P08LogK : Int := 1
def q11EdgeS005G011082P08LogDown : Rat := ((381697164197 : Rat) / 549755813888)
def q11EdgeS005G011082P08LogUp : Rat := ((763394328395 : Rat) / 1099511627776)
def q11EdgeS005G011082P08LogY : Rat := ((-168058649691 : Rat) / 931452978085)
theorem q11EdgeS005G011082P08LogK_exact : logRed q11EdgeS005G011082P08LogArgument = q11EdgeS005G011082P08LogK := by
  have hBridge1 : q11EdgeS005G011082P08LogArgument = N3.frac (789205569003449049437939686628312349212801) (568343690507555038615793327924970025000000) := by simp only [q11EdgeS005G011082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (568343690507555038615793327924970025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-115342618355596888461666819725013467372799 : Int) * 789205569003449049437939686628312349212801 + (160165474289656872231704575017904464702610 : Int) * 568343690507555038615793327924970025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G011082P08LogArgument.num = (789205569003449049437939686628312349212801 : Int) ∧ q11EdgeS005G011082P08LogArgument.den = (568343690507555038615793327924970025000000 : Nat) := N3.canonical hInt2 (-115342618355596888461666819725013467372799) (160165474289656872231704575017904464702610) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 139 ≤ 789205569003449049437939686628312349212801 := by decide +kernel
  have hInt6 : (789205569003449049437939686628312349212801 : Nat) < 2 ^ (139 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 789205569003449049437939686628312349212801 = 139 := N3.log2 hInt5 hInt6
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
  have hInt21 : (789205569003449049437939686628312349212801 : Int) * 1 * (1136687381015110077231586655849940050000000 : Int) = (789205569003449049437939686628312349212801 : Int) * 568343690507555038615793327924970025000000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G011082P08LogArgument / pow2z (1 : Int)) = N3.frac (789205569003449049437939686628312349212801) (1136687381015110077231586655849940050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (789205569003449049437939686628312349212801 : Int) * 3 ≤ (4 : Int) * 1136687381015110077231586655849940050000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G011082P08LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (1136687381015110077231586655849940050000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 1136687381015110077231586655849940050000000 ≤ (789205569003449049437939686628312349212801 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G011082P08LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (139 : Int) - 138 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G011082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G011082P08LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 789205569003449049437939686628312349212801 : Int) - (Nat.log2 568343690507555038615793327924970025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G011082P08LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS005G011082P08LogDown_exact : rdn (q11EdgeS005G011082P08LogArgument / pow2z q11EdgeS005G011082P08LogK) = q11EdgeS005G011082P08LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G011082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G011082P08LogK]
  have hBridge8 : pow2z q11EdgeS005G011082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082P08LogArgument = N3.frac (789205569003449049437939686628312349212801) (568343690507555038615793327924970025000000) := by simp only [q11EdgeS005G011082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (568343690507555038615793327924970025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1136687381015110077231586655849940050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (789205569003449049437939686628312349212801 : Int) * 1 * (1136687381015110077231586655849940050000000 : Int) = (789205569003449049437939686628312349212801 : Int) * 568343690507555038615793327924970025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G011082P08LogArgument / pow2z q11EdgeS005G011082P08LogK) = N3.frac (789205569003449049437939686628312349212801) (1136687381015110077231586655849940050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1136687381015110077231586655849940050000000 : Nat) := by decide +kernel
  have hInt17 : (763394328394 : Int) * 1136687381015110077231586655849940050000000 ≤ (789205569003449049437939686628312349212801 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (789205569003449049437939686628312349212801 : Int) * 1099511627776 < ((763394328394 : Int)+1) * 1136687381015110077231586655849940050000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G011082P08LogArgument / pow2z q11EdgeS005G011082P08LogK)) = N3.frac (763394328394) 1099511627776 := root129_rdn_cert (763394328394 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G011082P08LogDown = N3.frac (381697164197) (549755813888) := by simp only [q11EdgeS005G011082P08LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (763394328394 : Int) * 549755813888 = (381697164197 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G011082P08LogArgument / pow2z q11EdgeS005G011082P08LogK)) = q11EdgeS005G011082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G011082P08LogUp_exact : rup (q11EdgeS005G011082P08LogArgument / pow2z q11EdgeS005G011082P08LogK) = q11EdgeS005G011082P08LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G011082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G011082P08LogK]
  have hBridge8 : pow2z q11EdgeS005G011082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082P08LogArgument = N3.frac (789205569003449049437939686628312349212801) (568343690507555038615793327924970025000000) := by simp only [q11EdgeS005G011082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (568343690507555038615793327924970025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1136687381015110077231586655849940050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (789205569003449049437939686628312349212801 : Int) * 1 * (1136687381015110077231586655849940050000000 : Int) = (789205569003449049437939686628312349212801 : Int) * 568343690507555038615793327924970025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G011082P08LogArgument / pow2z q11EdgeS005G011082P08LogK) = N3.frac (789205569003449049437939686628312349212801) (1136687381015110077231586655849940050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1136687381015110077231586655849940050000000 : Nat) := by decide +kernel
  have hInt17 : ((763394328395 : Int)-1) * 1136687381015110077231586655849940050000000 < (789205569003449049437939686628312349212801 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (789205569003449049437939686628312349212801 : Int) * 1099511627776 ≤ (763394328395 : Int) * 1136687381015110077231586655849940050000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G011082P08LogArgument / pow2z q11EdgeS005G011082P08LogK)) = N3.frac (763394328395) 1099511627776 := root129_rup_cert (763394328395 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G011082P08LogUp = N3.frac (763394328395) (1099511627776) := by simp only [q11EdgeS005G011082P08LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (763394328395 : Int) * 1099511627776 = (763394328395 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G011082P08LogArgument / pow2z q11EdgeS005G011082P08LogK)) = q11EdgeS005G011082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G011082P08LogY_exact : logCoordinate q11EdgeS005G011082P08LogDown = q11EdgeS005G011082P08LogY := by
  have hBridge1 : q11EdgeS005G011082P08LogDown = N3.frac (381697164197) (549755813888) := by simp only [q11EdgeS005G011082P08LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((381697164197 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-168058649691 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G011082P08LogDown - (1 : Rat)) = N3.frac (-168058649691) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((381697164197 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (931452978085 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G011082P08LogDown + (1 : Rat)) = N3.frac (931452978085) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (931452978085 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (931452978085 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-168058649691 : Int) * 549755813888 * (931452978085 : Int) = (-168058649691 : Int) * 549755813888 * (931452978085 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G011082P08LogDown - (1 : Rat)) / (q11EdgeS005G011082P08LogDown + (1 : Rat))) = N3.frac (-168058649691) (931452978085) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G011082P08LogDown = ((q11EdgeS005G011082P08LogDown - (1 : Rat)) / (q11EdgeS005G011082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G011082P08LogDown = N3.frac (-168058649691) (931452978085) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G011082P08LogY = N3.frac (-168058649691) (931452978085) := by simp only [q11EdgeS005G011082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (931452978085 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (931452978085 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-168058649691 : Int) * 931452978085 = (-168058649691 : Int) * 931452978085 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G011082P08LogDown = q11EdgeS005G011082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G011082P08LogH0 : Rat := ((5467420833968407399478044089849635074679608538169891185510786293573549458152959116920519968962347756323500759426960472676 : Rat) / 5407568643281972569473042170160536582347020133585623305502648184694488122395843949780017315537770595757847280829482421875)
def q11EdgeS005G011082P08LogH1 : Rat := ((6357400417222035068464461845636427116381436074839242615591526003192090592837187866382695819569163 : Rat) / 18698269912081166673011289062963674539132265548927705974761764510923320391219138910426874512890625)
def q11EdgeS005G011082P08LogH2 : Rat := ((1471050616542997158743793026751305360233985291047184567166818151729584416 : Rat) / 7183867254060916923132365809806776181332972532935950773191114041257171875)
def q11EdgeS005G011082P08LogH3 : Rat := ((1213621229337632610213506468064736121131995069761 : Rat) / 8280116123036214870850313177062921595721001206875)
def q11EdgeS005G011082P08LogH4 : Rat := ((9797844541841230682498804 : Rat) / 85892860387958133536455275)
def q11EdgeS005G011082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G011082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G011082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G011082P08LogP1 : Rat := ((28243709735962254395481 : Rat) / 867604650383415490267225)
def q11EdgeS005G011082P08LogP2 : Rat := ((797707139649289037900312452936692504753221361 : Rat) / 752737829366928624622755743369356508701909200625)
def q11EdgeS005G011082P08LogP3 : Rat := ((22530208906559226487007943056065996692141705235610544074816431069641 : Rat) / 653078841278265174830215073618797834666633866630540979381010367387015625)
def q11EdgeS005G011082P08LogP4 : Rat := ((636336680647450323036617882813915633122180535499550554589220319302237965970098306666692321 : Rat) / 566614239760035353727614820089808319367644410573566847720053470027979405794519360922026500390625)
def q11EdgeS005G011082P08LogP5 : Rat := ((17972508502552296559637017720584057069735517321680688298575875737589875335385561052584037302681144706501679801401 : Rat) / 491597149389270233588458379105503325667910921235056664136604380426771647490531268161819755957979145068895207348134765625)
def q11EdgeS005G011082P08LogP6 : Rat := ((507610313373200695992427638132809197097794900859498737140916703139575587188550281158062206450048859215607010320734147406343147391868881 : Rat) / 426511972925361476814989971642678491879961980713378674161704347653375678382326925127825142774250650021649329860198408207982369781749843994140625)
theorem q11EdgeS005G011082P08LogH6_exact : hsum (q11EdgeS005G011082P08LogY ^ 2) 6 0 = q11EdgeS005G011082P08LogH6 := by
  have hBridge1 : q11EdgeS005G011082P08LogY = N3.frac (-168058649691) (931452978085) := by simp only [q11EdgeS005G011082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (931452978085 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (931452978085 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (867604650383415490267225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-168058649691 : Int) * (-168058649691 : Int) * (867604650383415490267225 : Int) = (28243709735962254395481 : Int) * 931452978085 * 931452978085 := by decide +kernel
  have hBridge6 : (q11EdgeS005G011082P08LogY * q11EdgeS005G011082P08LogY) = N3.frac (28243709735962254395481) (867604650383415490267225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082P08LogY ^ 2) = (q11EdgeS005G011082P08LogY * q11EdgeS005G011082P08LogY) := pow_two q11EdgeS005G011082P08LogY
  have hBridge8 : (q11EdgeS005G011082P08LogY ^ 2) = N3.frac (28243709735962254395481) (867604650383415490267225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082P08LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G011082P08LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G011082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G011082P08LogH5_exact : hsum (q11EdgeS005G011082P08LogY ^ 2) 5 1 = q11EdgeS005G011082P08LogH5 := by
  have hBridge1 : q11EdgeS005G011082P08LogY = N3.frac (-168058649691) (931452978085) := by simp only [q11EdgeS005G011082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (931452978085 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (931452978085 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (867604650383415490267225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-168058649691 : Int) * (-168058649691 : Int) * (867604650383415490267225 : Int) = (28243709735962254395481 : Int) * 931452978085 * 931452978085 := by decide +kernel
  have hBridge6 : (q11EdgeS005G011082P08LogY * q11EdgeS005G011082P08LogY) = N3.frac (28243709735962254395481) (867604650383415490267225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082P08LogY ^ 2) = (q11EdgeS005G011082P08LogY * q11EdgeS005G011082P08LogY) := pow_two q11EdgeS005G011082P08LogY
  have hBridge8 : (q11EdgeS005G011082P08LogY ^ 2) = N3.frac (28243709735962254395481) (867604650383415490267225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082P08LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G011082P08LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G011082P08LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G011082P08LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (867604650383415490267225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (28243709735962254395481 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 867604650383415490267225 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G011082P08LogY ^ 2) * q11EdgeS005G011082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G011082P08LogY ^ 2) * q11EdgeS005G011082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G011082P08LogY ^ 2) * q11EdgeS005G011082P08LogH6)) = q11EdgeS005G011082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G011082P08LogY ^ 2) 5 0 q11EdgeS005G011082P08LogH6 q11EdgeS005G011082P08LogH5 q11EdgeS005G011082P08LogH6_exact hBridge32
theorem q11EdgeS005G011082P08LogH4_exact : hsum (q11EdgeS005G011082P08LogY ^ 2) 4 2 = q11EdgeS005G011082P08LogH4 := by
  have hBridge1 : q11EdgeS005G011082P08LogY = N3.frac (-168058649691) (931452978085) := by simp only [q11EdgeS005G011082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (931452978085 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (931452978085 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (867604650383415490267225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-168058649691 : Int) * (-168058649691 : Int) * (867604650383415490267225 : Int) = (28243709735962254395481 : Int) * 931452978085 * 931452978085 := by decide +kernel
  have hBridge6 : (q11EdgeS005G011082P08LogY * q11EdgeS005G011082P08LogY) = N3.frac (28243709735962254395481) (867604650383415490267225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082P08LogY ^ 2) = (q11EdgeS005G011082P08LogY * q11EdgeS005G011082P08LogY) := pow_two q11EdgeS005G011082P08LogY
  have hBridge8 : (q11EdgeS005G011082P08LogY ^ 2) = N3.frac (28243709735962254395481) (867604650383415490267225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082P08LogH4 = N3.frac (9797844541841230682498804) (85892860387958133536455275) := by simp only [q11EdgeS005G011082P08LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G011082P08LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G011082P08LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (867604650383415490267225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9543651154217570392939475 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (28243709735962254395481 : Int) * (1 : Int) * (9543651154217570392939475 : Int) = (28243709735962254395481 : Int) * 867604650383415490267225 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G011082P08LogY ^ 2) * q11EdgeS005G011082P08LogH5) = N3.frac (28243709735962254395481) (9543651154217570392939475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (9543651154217570392939475 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (85892860387958133536455275 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 9543651154217570392939475 + (28243709735962254395481 : Int) * 9) * (85892860387958133536455275 : Int) = (9797844541841230682498804 : Int) * 9 * 9543651154217570392939475 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G011082P08LogY ^ 2) * q11EdgeS005G011082P08LogH5)) = N3.frac (9797844541841230682498804) (85892860387958133536455275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (85892860387958133536455275 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (85892860387958133536455275 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (9797844541841230682498804 : Int) * 85892860387958133536455275 = (9797844541841230682498804 : Int) * 85892860387958133536455275 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G011082P08LogY ^ 2) * q11EdgeS005G011082P08LogH5)) = q11EdgeS005G011082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G011082P08LogY ^ 2) 4 1 q11EdgeS005G011082P08LogH5 q11EdgeS005G011082P08LogH4 q11EdgeS005G011082P08LogH5_exact hBridge32
theorem q11EdgeS005G011082P08LogH3_exact : hsum (q11EdgeS005G011082P08LogY ^ 2) 3 3 = q11EdgeS005G011082P08LogH3 := by
  have hBridge1 : q11EdgeS005G011082P08LogY = N3.frac (-168058649691) (931452978085) := by simp only [q11EdgeS005G011082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (931452978085 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (931452978085 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (867604650383415490267225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-168058649691 : Int) * (-168058649691 : Int) * (867604650383415490267225 : Int) = (28243709735962254395481 : Int) * 931452978085 * 931452978085 := by decide +kernel
  have hBridge6 : (q11EdgeS005G011082P08LogY * q11EdgeS005G011082P08LogY) = N3.frac (28243709735962254395481) (867604650383415490267225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082P08LogY ^ 2) = (q11EdgeS005G011082P08LogY * q11EdgeS005G011082P08LogY) := pow_two q11EdgeS005G011082P08LogY
  have hBridge8 : (q11EdgeS005G011082P08LogY ^ 2) = N3.frac (28243709735962254395481) (867604650383415490267225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082P08LogH3 = N3.frac (1213621229337632610213506468064736121131995069761) (8280116123036214870850313177062921595721001206875) := by simp only [q11EdgeS005G011082P08LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G011082P08LogH4 = N3.frac (9797844541841230682498804) (85892860387958133536455275) := by simp only [q11EdgeS005G011082P08LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (867604650383415490267225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (85892860387958133536455275 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (8280116123036214870850313177062921595721001206875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (28243709735962254395481 : Int) * (9797844541841230682498804 : Int) * (8280116123036214870850313177062921595721001206875 : Int) = (30747497475316200092033157055747321743280611636 : Int) * 867604650383415490267225 * 85892860387958133536455275 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G011082P08LogY ^ 2) * q11EdgeS005G011082P08LogH4) = N3.frac (30747497475316200092033157055747321743280611636) (8280116123036214870850313177062921595721001206875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (8280116123036214870850313177062921595721001206875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (8280116123036214870850313177062921595721001206875 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 8280116123036214870850313177062921595721001206875 + (30747497475316200092033157055747321743280611636 : Int) * 7) * (8280116123036214870850313177062921595721001206875 : Int) = (1213621229337632610213506468064736121131995069761 : Int) * 7 * 8280116123036214870850313177062921595721001206875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G011082P08LogY ^ 2) * q11EdgeS005G011082P08LogH4)) = N3.frac (1213621229337632610213506468064736121131995069761) (8280116123036214870850313177062921595721001206875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8280116123036214870850313177062921595721001206875 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8280116123036214870850313177062921595721001206875 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1213621229337632610213506468064736121131995069761 : Int) * 8280116123036214870850313177062921595721001206875 = (1213621229337632610213506468064736121131995069761 : Int) * 8280116123036214870850313177062921595721001206875 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G011082P08LogY ^ 2) * q11EdgeS005G011082P08LogH4)) = q11EdgeS005G011082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G011082P08LogY ^ 2) 3 2 q11EdgeS005G011082P08LogH4 q11EdgeS005G011082P08LogH3 q11EdgeS005G011082P08LogH4_exact hBridge32
theorem q11EdgeS005G011082P08LogH2_exact : hsum (q11EdgeS005G011082P08LogY ^ 2) 2 4 = q11EdgeS005G011082P08LogH2 := by
  have hBridge1 : q11EdgeS005G011082P08LogY = N3.frac (-168058649691) (931452978085) := by simp only [q11EdgeS005G011082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (931452978085 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (931452978085 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (867604650383415490267225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-168058649691 : Int) * (-168058649691 : Int) * (867604650383415490267225 : Int) = (28243709735962254395481 : Int) * 931452978085 * 931452978085 := by decide +kernel
  have hBridge6 : (q11EdgeS005G011082P08LogY * q11EdgeS005G011082P08LogY) = N3.frac (28243709735962254395481) (867604650383415490267225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082P08LogY ^ 2) = (q11EdgeS005G011082P08LogY * q11EdgeS005G011082P08LogY) := pow_two q11EdgeS005G011082P08LogY
  have hBridge8 : (q11EdgeS005G011082P08LogY ^ 2) = N3.frac (28243709735962254395481) (867604650383415490267225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082P08LogH2 = N3.frac (1471050616542997158743793026751305360233985291047184567166818151729584416) (7183867254060916923132365809806776181332972532935950773191114041257171875) := by simp only [q11EdgeS005G011082P08LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G011082P08LogH3 = N3.frac (1213621229337632610213506468064736121131995069761) (8280116123036214870850313177062921595721001206875) := by simp only [q11EdgeS005G011082P08LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (867604650383415490267225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (8280116123036214870850313177062921595721001206875 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (7183867254060916923132365809806776181332972532935950773191114041257171875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (28243709735962254395481 : Int) * (1213621229337632610213506468064736121131995069761 : Int) * (7183867254060916923132365809806776181332972532935950773191114041257171875 : Int) = (34277165730813774117319864789950123967390784459994412528595343478150041 : Int) * 867604650383415490267225 * 8280116123036214870850313177062921595721001206875 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G011082P08LogY ^ 2) * q11EdgeS005G011082P08LogH3) = N3.frac (34277165730813774117319864789950123967390784459994412528595343478150041) (7183867254060916923132365809806776181332972532935950773191114041257171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (7183867254060916923132365809806776181332972532935950773191114041257171875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (7183867254060916923132365809806776181332972532935950773191114041257171875 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 7183867254060916923132365809806776181332972532935950773191114041257171875 + (34277165730813774117319864789950123967390784459994412528595343478150041 : Int) * 5) * (7183867254060916923132365809806776181332972532935950773191114041257171875 : Int) = (1471050616542997158743793026751305360233985291047184567166818151729584416 : Int) * 5 * 7183867254060916923132365809806776181332972532935950773191114041257171875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G011082P08LogY ^ 2) * q11EdgeS005G011082P08LogH3)) = N3.frac (1471050616542997158743793026751305360233985291047184567166818151729584416) (7183867254060916923132365809806776181332972532935950773191114041257171875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7183867254060916923132365809806776181332972532935950773191114041257171875 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (7183867254060916923132365809806776181332972532935950773191114041257171875 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1471050616542997158743793026751305360233985291047184567166818151729584416 : Int) * 7183867254060916923132365809806776181332972532935950773191114041257171875 = (1471050616542997158743793026751305360233985291047184567166818151729584416 : Int) * 7183867254060916923132365809806776181332972532935950773191114041257171875 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G011082P08LogY ^ 2) * q11EdgeS005G011082P08LogH3)) = q11EdgeS005G011082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G011082P08LogY ^ 2) 2 3 q11EdgeS005G011082P08LogH3 q11EdgeS005G011082P08LogH2 q11EdgeS005G011082P08LogH3_exact hBridge32
theorem q11EdgeS005G011082P08LogH1_exact : hsum (q11EdgeS005G011082P08LogY ^ 2) 1 5 = q11EdgeS005G011082P08LogH1 := by
  have hBridge1 : q11EdgeS005G011082P08LogY = N3.frac (-168058649691) (931452978085) := by simp only [q11EdgeS005G011082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (931452978085 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (931452978085 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (867604650383415490267225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-168058649691 : Int) * (-168058649691 : Int) * (867604650383415490267225 : Int) = (28243709735962254395481 : Int) * 931452978085 * 931452978085 := by decide +kernel
  have hBridge6 : (q11EdgeS005G011082P08LogY * q11EdgeS005G011082P08LogY) = N3.frac (28243709735962254395481) (867604650383415490267225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082P08LogY ^ 2) = (q11EdgeS005G011082P08LogY * q11EdgeS005G011082P08LogY) := pow_two q11EdgeS005G011082P08LogY
  have hBridge8 : (q11EdgeS005G011082P08LogY ^ 2) = N3.frac (28243709735962254395481) (867604650383415490267225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082P08LogH1 = N3.frac (6357400417222035068464461845636427116381436074839242615591526003192090592837187866382695819569163) (18698269912081166673011289062963674539132265548927705974761764510923320391219138910426874512890625) := by simp only [q11EdgeS005G011082P08LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G011082P08LogH2 = N3.frac (1471050616542997158743793026751305360233985291047184567166818151729584416) (7183867254060916923132365809806776181332972532935950773191114041257171875) := by simp only [q11EdgeS005G011082P08LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (867604650383415490267225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (7183867254060916923132365809806776181332972532935950773191114041257171875 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (6232756637360388891003763020987891513044088516309235324920588170307773463739712970142291504296875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (28243709735962254395481 : Int) * (1471050616542997158743793026751305360233985291047184567166818151729584416 : Int) * (6232756637360388891003763020987891513044088516309235324920588170307773463739712970142291504296875 : Int) = (41547926620548725820232941549511867779115852843335763556979277628105709699158298746801438424096 : Int) * 867604650383415490267225 * 7183867254060916923132365809806776181332972532935950773191114041257171875 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G011082P08LogY ^ 2) * q11EdgeS005G011082P08LogH2) = N3.frac (41547926620548725820232941549511867779115852843335763556979277628105709699158298746801438424096) (6232756637360388891003763020987891513044088516309235324920588170307773463739712970142291504296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (6232756637360388891003763020987891513044088516309235324920588170307773463739712970142291504296875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (18698269912081166673011289062963674539132265548927705974761764510923320391219138910426874512890625 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 6232756637360388891003763020987891513044088516309235324920588170307773463739712970142291504296875 + (41547926620548725820232941549511867779115852843335763556979277628105709699158298746801438424096 : Int) * 3) * (18698269912081166673011289062963674539132265548927705974761764510923320391219138910426874512890625 : Int) = (6357400417222035068464461845636427116381436074839242615591526003192090592837187866382695819569163 : Int) * 3 * 6232756637360388891003763020987891513044088516309235324920588170307773463739712970142291504296875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G011082P08LogY ^ 2) * q11EdgeS005G011082P08LogH2)) = N3.frac (6357400417222035068464461845636427116381436074839242615591526003192090592837187866382695819569163) (18698269912081166673011289062963674539132265548927705974761764510923320391219138910426874512890625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18698269912081166673011289062963674539132265548927705974761764510923320391219138910426874512890625 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (18698269912081166673011289062963674539132265548927705974761764510923320391219138910426874512890625 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (6357400417222035068464461845636427116381436074839242615591526003192090592837187866382695819569163 : Int) * 18698269912081166673011289062963674539132265548927705974761764510923320391219138910426874512890625 = (6357400417222035068464461845636427116381436074839242615591526003192090592837187866382695819569163 : Int) * 18698269912081166673011289062963674539132265548927705974761764510923320391219138910426874512890625 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G011082P08LogY ^ 2) * q11EdgeS005G011082P08LogH2)) = q11EdgeS005G011082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G011082P08LogY ^ 2) 1 4 q11EdgeS005G011082P08LogH2 q11EdgeS005G011082P08LogH1 q11EdgeS005G011082P08LogH2_exact hBridge32
theorem q11EdgeS005G011082P08LogH0_exact : hsum (q11EdgeS005G011082P08LogY ^ 2) 0 6 = q11EdgeS005G011082P08LogH0 := by
  have hBridge1 : q11EdgeS005G011082P08LogY = N3.frac (-168058649691) (931452978085) := by simp only [q11EdgeS005G011082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (931452978085 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (931452978085 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (867604650383415490267225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-168058649691 : Int) * (-168058649691 : Int) * (867604650383415490267225 : Int) = (28243709735962254395481 : Int) * 931452978085 * 931452978085 := by decide +kernel
  have hBridge6 : (q11EdgeS005G011082P08LogY * q11EdgeS005G011082P08LogY) = N3.frac (28243709735962254395481) (867604650383415490267225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082P08LogY ^ 2) = (q11EdgeS005G011082P08LogY * q11EdgeS005G011082P08LogY) := pow_two q11EdgeS005G011082P08LogY
  have hBridge8 : (q11EdgeS005G011082P08LogY ^ 2) = N3.frac (28243709735962254395481) (867604650383415490267225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082P08LogH0 = N3.frac (5467420833968407399478044089849635074679608538169891185510786293573549458152959116920519968962347756323500759426960472676) (5407568643281972569473042170160536582347020133585623305502648184694488122395843949780017315537770595757847280829482421875) := by simp only [q11EdgeS005G011082P08LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G011082P08LogH1 = N3.frac (6357400417222035068464461845636427116381436074839242615591526003192090592837187866382695819569163) (18698269912081166673011289062963674539132265548927705974761764510923320391219138910426874512890625) := by simp only [q11EdgeS005G011082P08LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (867604650383415490267225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (18698269912081166673011289062963674539132265548927705974761764510923320391219138910426874512890625 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (5407568643281972569473042170160536582347020133585623305502648184694488122395843949780017315537770595757847280829482421875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (28243709735962254395481 : Int) * (6357400417222035068464461845636427116381436074839242615591526003192090592837187866382695819569163 : Int) * (5407568643281972569473042170160536582347020133585623305502648184694488122395843949780017315537770595757847280829482421875 : Int) = (59852190686434830005001919689098492332588404584267880008138108879061335757115167140502653424577160565653478597478050801 : Int) * 867604650383415490267225 * 18698269912081166673011289062963674539132265548927705974761764510923320391219138910426874512890625 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G011082P08LogY ^ 2) * q11EdgeS005G011082P08LogH1) = N3.frac (59852190686434830005001919689098492332588404584267880008138108879061335757115167140502653424577160565653478597478050801) (5407568643281972569473042170160536582347020133585623305502648184694488122395843949780017315537770595757847280829482421875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (5407568643281972569473042170160536582347020133585623305502648184694488122395843949780017315537770595757847280829482421875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (5407568643281972569473042170160536582347020133585623305502648184694488122395843949780017315537770595757847280829482421875 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 5407568643281972569473042170160536582347020133585623305502648184694488122395843949780017315537770595757847280829482421875 + (59852190686434830005001919689098492332588404584267880008138108879061335757115167140502653424577160565653478597478050801 : Int) * 1) * (5407568643281972569473042170160536582347020133585623305502648184694488122395843949780017315537770595757847280829482421875 : Int) = (5467420833968407399478044089849635074679608538169891185510786293573549458152959116920519968962347756323500759426960472676 : Int) * 1 * 5407568643281972569473042170160536582347020133585623305502648184694488122395843949780017315537770595757847280829482421875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G011082P08LogY ^ 2) * q11EdgeS005G011082P08LogH1)) = N3.frac (5467420833968407399478044089849635074679608538169891185510786293573549458152959116920519968962347756323500759426960472676) (5407568643281972569473042170160536582347020133585623305502648184694488122395843949780017315537770595757847280829482421875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5407568643281972569473042170160536582347020133585623305502648184694488122395843949780017315537770595757847280829482421875 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (5407568643281972569473042170160536582347020133585623305502648184694488122395843949780017315537770595757847280829482421875 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (5467420833968407399478044089849635074679608538169891185510786293573549458152959116920519968962347756323500759426960472676 : Int) * 5407568643281972569473042170160536582347020133585623305502648184694488122395843949780017315537770595757847280829482421875 = (5467420833968407399478044089849635074679608538169891185510786293573549458152959116920519968962347756323500759426960472676 : Int) * 5407568643281972569473042170160536582347020133585623305502648184694488122395843949780017315537770595757847280829482421875 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G011082P08LogY ^ 2) * q11EdgeS005G011082P08LogH1)) = q11EdgeS005G011082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G011082P08LogY ^ 2) 0 5 q11EdgeS005G011082P08LogH1 q11EdgeS005G011082P08LogH0 q11EdgeS005G011082P08LogH1_exact hBridge32
theorem q11EdgeS005G011082P08LogP0_exact : (q11EdgeS005G011082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G011082P08LogP0 := by
  have hBridge1 : q11EdgeS005G011082P08LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G011082P08LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G011082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G011082P08LogP1_exact : (q11EdgeS005G011082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G011082P08LogP1 := by
  have hBridge1 : q11EdgeS005G011082P08LogP1 = N3.frac (28243709735962254395481) (867604650383415490267225) := by simp only [q11EdgeS005G011082P08LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G011082P08LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G011082P08LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G011082P08LogY = N3.frac (-168058649691) (931452978085) := by simp only [q11EdgeS005G011082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (931452978085 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (931452978085 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (867604650383415490267225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-168058649691 : Int) * (-168058649691 : Int) * (867604650383415490267225 : Int) = (28243709735962254395481 : Int) * 931452978085 * 931452978085 := by decide +kernel
  have hBridge8 : (q11EdgeS005G011082P08LogY * q11EdgeS005G011082P08LogY) = N3.frac (28243709735962254395481) (867604650383415490267225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082P08LogY ^ 2) = (q11EdgeS005G011082P08LogY * q11EdgeS005G011082P08LogY) := pow_two q11EdgeS005G011082P08LogY
  have hBridge10 : (q11EdgeS005G011082P08LogY ^ 2) = N3.frac (28243709735962254395481) (867604650383415490267225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (867604650383415490267225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (867604650383415490267225 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (28243709735962254395481 : Int) * (867604650383415490267225 : Int) = (28243709735962254395481 : Int) * 1 * 867604650383415490267225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G011082P08LogP0 * (q11EdgeS005G011082P08LogY ^ 2)) = N3.frac (28243709735962254395481) (867604650383415490267225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (867604650383415490267225 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (867604650383415490267225 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (28243709735962254395481 : Int) * 867604650383415490267225 = (28243709735962254395481 : Int) * 867604650383415490267225 := by decide +kernel
  have hBridge19 : (q11EdgeS005G011082P08LogP0 * (q11EdgeS005G011082P08LogY ^ 2)) = q11EdgeS005G011082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082P08LogY ^ 2) 0 q11EdgeS005G011082P08LogP0 q11EdgeS005G011082P08LogP1 q11EdgeS005G011082P08LogP0_exact hBridge19
theorem q11EdgeS005G011082P08LogP2_exact : (q11EdgeS005G011082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G011082P08LogP2 := by
  have hBridge1 : q11EdgeS005G011082P08LogP2 = N3.frac (797707139649289037900312452936692504753221361) (752737829366928624622755743369356508701909200625) := by simp only [q11EdgeS005G011082P08LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G011082P08LogP1 = N3.frac (28243709735962254395481) (867604650383415490267225) := by simp only [q11EdgeS005G011082P08LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G011082P08LogY = N3.frac (-168058649691) (931452978085) := by simp only [q11EdgeS005G011082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (931452978085 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (931452978085 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (867604650383415490267225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-168058649691 : Int) * (-168058649691 : Int) * (867604650383415490267225 : Int) = (28243709735962254395481 : Int) * 931452978085 * 931452978085 := by decide +kernel
  have hBridge8 : (q11EdgeS005G011082P08LogY * q11EdgeS005G011082P08LogY) = N3.frac (28243709735962254395481) (867604650383415490267225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082P08LogY ^ 2) = (q11EdgeS005G011082P08LogY * q11EdgeS005G011082P08LogY) := pow_two q11EdgeS005G011082P08LogY
  have hBridge10 : (q11EdgeS005G011082P08LogY ^ 2) = N3.frac (28243709735962254395481) (867604650383415490267225) := hBridge9.trans hBridge8
  have hInt11 : (867604650383415490267225 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (867604650383415490267225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (752737829366928624622755743369356508701909200625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (28243709735962254395481 : Int) * (28243709735962254395481 : Int) * (752737829366928624622755743369356508701909200625 : Int) = (797707139649289037900312452936692504753221361 : Int) * 867604650383415490267225 * 867604650383415490267225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G011082P08LogP1 * (q11EdgeS005G011082P08LogY ^ 2)) = N3.frac (797707139649289037900312452936692504753221361) (752737829366928624622755743369356508701909200625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (752737829366928624622755743369356508701909200625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (752737829366928624622755743369356508701909200625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (797707139649289037900312452936692504753221361 : Int) * 752737829366928624622755743369356508701909200625 = (797707139649289037900312452936692504753221361 : Int) * 752737829366928624622755743369356508701909200625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G011082P08LogP1 * (q11EdgeS005G011082P08LogY ^ 2)) = q11EdgeS005G011082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082P08LogY ^ 2) 1 q11EdgeS005G011082P08LogP1 q11EdgeS005G011082P08LogP2 q11EdgeS005G011082P08LogP1_exact hBridge19
theorem q11EdgeS005G011082P08LogP3_exact : (q11EdgeS005G011082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G011082P08LogP3 := by
  have hBridge1 : q11EdgeS005G011082P08LogP3 = N3.frac (22530208906559226487007943056065996692141705235610544074816431069641) (653078841278265174830215073618797834666633866630540979381010367387015625) := by simp only [q11EdgeS005G011082P08LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G011082P08LogP2 = N3.frac (797707139649289037900312452936692504753221361) (752737829366928624622755743369356508701909200625) := by simp only [q11EdgeS005G011082P08LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G011082P08LogY = N3.frac (-168058649691) (931452978085) := by simp only [q11EdgeS005G011082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (931452978085 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (931452978085 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (867604650383415490267225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-168058649691 : Int) * (-168058649691 : Int) * (867604650383415490267225 : Int) = (28243709735962254395481 : Int) * 931452978085 * 931452978085 := by decide +kernel
  have hBridge8 : (q11EdgeS005G011082P08LogY * q11EdgeS005G011082P08LogY) = N3.frac (28243709735962254395481) (867604650383415490267225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082P08LogY ^ 2) = (q11EdgeS005G011082P08LogY * q11EdgeS005G011082P08LogY) := pow_two q11EdgeS005G011082P08LogY
  have hBridge10 : (q11EdgeS005G011082P08LogY ^ 2) = N3.frac (28243709735962254395481) (867604650383415490267225) := hBridge9.trans hBridge8
  have hInt11 : (752737829366928624622755743369356508701909200625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (867604650383415490267225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (653078841278265174830215073618797834666633866630540979381010367387015625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (797707139649289037900312452936692504753221361 : Int) * (28243709735962254395481 : Int) * (653078841278265174830215073618797834666633866630540979381010367387015625 : Int) = (22530208906559226487007943056065996692141705235610544074816431069641 : Int) * 752737829366928624622755743369356508701909200625 * 867604650383415490267225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G011082P08LogP2 * (q11EdgeS005G011082P08LogY ^ 2)) = N3.frac (22530208906559226487007943056065996692141705235610544074816431069641) (653078841278265174830215073618797834666633866630540979381010367387015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (653078841278265174830215073618797834666633866630540979381010367387015625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (653078841278265174830215073618797834666633866630540979381010367387015625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (22530208906559226487007943056065996692141705235610544074816431069641 : Int) * 653078841278265174830215073618797834666633866630540979381010367387015625 = (22530208906559226487007943056065996692141705235610544074816431069641 : Int) * 653078841278265174830215073618797834666633866630540979381010367387015625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G011082P08LogP2 * (q11EdgeS005G011082P08LogY ^ 2)) = q11EdgeS005G011082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082P08LogY ^ 2) 2 q11EdgeS005G011082P08LogP2 q11EdgeS005G011082P08LogP3 q11EdgeS005G011082P08LogP2_exact hBridge19
theorem q11EdgeS005G011082P08LogP4_exact : (q11EdgeS005G011082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G011082P08LogP4 := by
  have hBridge1 : q11EdgeS005G011082P08LogP4 = N3.frac (636336680647450323036617882813915633122180535499550554589220319302237965970098306666692321) (566614239760035353727614820089808319367644410573566847720053470027979405794519360922026500390625) := by simp only [q11EdgeS005G011082P08LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G011082P08LogP3 = N3.frac (22530208906559226487007943056065996692141705235610544074816431069641) (653078841278265174830215073618797834666633866630540979381010367387015625) := by simp only [q11EdgeS005G011082P08LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G011082P08LogY = N3.frac (-168058649691) (931452978085) := by simp only [q11EdgeS005G011082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (931452978085 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (931452978085 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (867604650383415490267225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-168058649691 : Int) * (-168058649691 : Int) * (867604650383415490267225 : Int) = (28243709735962254395481 : Int) * 931452978085 * 931452978085 := by decide +kernel
  have hBridge8 : (q11EdgeS005G011082P08LogY * q11EdgeS005G011082P08LogY) = N3.frac (28243709735962254395481) (867604650383415490267225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082P08LogY ^ 2) = (q11EdgeS005G011082P08LogY * q11EdgeS005G011082P08LogY) := pow_two q11EdgeS005G011082P08LogY
  have hBridge10 : (q11EdgeS005G011082P08LogY ^ 2) = N3.frac (28243709735962254395481) (867604650383415490267225) := hBridge9.trans hBridge8
  have hInt11 : (653078841278265174830215073618797834666633866630540979381010367387015625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (867604650383415490267225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (566614239760035353727614820089808319367644410573566847720053470027979405794519360922026500390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (22530208906559226487007943056065996692141705235610544074816431069641 : Int) * (28243709735962254395481 : Int) * (566614239760035353727614820089808319367644410573566847720053470027979405794519360922026500390625 : Int) = (636336680647450323036617882813915633122180535499550554589220319302237965970098306666692321 : Int) * 653078841278265174830215073618797834666633866630540979381010367387015625 * 867604650383415490267225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G011082P08LogP3 * (q11EdgeS005G011082P08LogY ^ 2)) = N3.frac (636336680647450323036617882813915633122180535499550554589220319302237965970098306666692321) (566614239760035353727614820089808319367644410573566847720053470027979405794519360922026500390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (566614239760035353727614820089808319367644410573566847720053470027979405794519360922026500390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (566614239760035353727614820089808319367644410573566847720053470027979405794519360922026500390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (636336680647450323036617882813915633122180535499550554589220319302237965970098306666692321 : Int) * 566614239760035353727614820089808319367644410573566847720053470027979405794519360922026500390625 = (636336680647450323036617882813915633122180535499550554589220319302237965970098306666692321 : Int) * 566614239760035353727614820089808319367644410573566847720053470027979405794519360922026500390625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G011082P08LogP3 * (q11EdgeS005G011082P08LogY ^ 2)) = q11EdgeS005G011082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082P08LogY ^ 2) 3 q11EdgeS005G011082P08LogP3 q11EdgeS005G011082P08LogP4 q11EdgeS005G011082P08LogP3_exact hBridge19
theorem q11EdgeS005G011082P08LogP5_exact : (q11EdgeS005G011082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G011082P08LogP5 := by
  have hBridge1 : q11EdgeS005G011082P08LogP5 = N3.frac (17972508502552296559637017720584057069735517321680688298575875737589875335385561052584037302681144706501679801401) (491597149389270233588458379105503325667910921235056664136604380426771647490531268161819755957979145068895207348134765625) := by simp only [q11EdgeS005G011082P08LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G011082P08LogP4 = N3.frac (636336680647450323036617882813915633122180535499550554589220319302237965970098306666692321) (566614239760035353727614820089808319367644410573566847720053470027979405794519360922026500390625) := by simp only [q11EdgeS005G011082P08LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G011082P08LogY = N3.frac (-168058649691) (931452978085) := by simp only [q11EdgeS005G011082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (931452978085 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (931452978085 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (867604650383415490267225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-168058649691 : Int) * (-168058649691 : Int) * (867604650383415490267225 : Int) = (28243709735962254395481 : Int) * 931452978085 * 931452978085 := by decide +kernel
  have hBridge8 : (q11EdgeS005G011082P08LogY * q11EdgeS005G011082P08LogY) = N3.frac (28243709735962254395481) (867604650383415490267225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082P08LogY ^ 2) = (q11EdgeS005G011082P08LogY * q11EdgeS005G011082P08LogY) := pow_two q11EdgeS005G011082P08LogY
  have hBridge10 : (q11EdgeS005G011082P08LogY ^ 2) = N3.frac (28243709735962254395481) (867604650383415490267225) := hBridge9.trans hBridge8
  have hInt11 : (566614239760035353727614820089808319367644410573566847720053470027979405794519360922026500390625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (867604650383415490267225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (491597149389270233588458379105503325667910921235056664136604380426771647490531268161819755957979145068895207348134765625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (636336680647450323036617882813915633122180535499550554589220319302237965970098306666692321 : Int) * (28243709735962254395481 : Int) * (491597149389270233588458379105503325667910921235056664136604380426771647490531268161819755957979145068895207348134765625 : Int) = (17972508502552296559637017720584057069735517321680688298575875737589875335385561052584037302681144706501679801401 : Int) * 566614239760035353727614820089808319367644410573566847720053470027979405794519360922026500390625 * 867604650383415490267225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G011082P08LogP4 * (q11EdgeS005G011082P08LogY ^ 2)) = N3.frac (17972508502552296559637017720584057069735517321680688298575875737589875335385561052584037302681144706501679801401) (491597149389270233588458379105503325667910921235056664136604380426771647490531268161819755957979145068895207348134765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (491597149389270233588458379105503325667910921235056664136604380426771647490531268161819755957979145068895207348134765625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (491597149389270233588458379105503325667910921235056664136604380426771647490531268161819755957979145068895207348134765625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (17972508502552296559637017720584057069735517321680688298575875737589875335385561052584037302681144706501679801401 : Int) * 491597149389270233588458379105503325667910921235056664136604380426771647490531268161819755957979145068895207348134765625 = (17972508502552296559637017720584057069735517321680688298575875737589875335385561052584037302681144706501679801401 : Int) * 491597149389270233588458379105503325667910921235056664136604380426771647490531268161819755957979145068895207348134765625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G011082P08LogP4 * (q11EdgeS005G011082P08LogY ^ 2)) = q11EdgeS005G011082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082P08LogY ^ 2) 4 q11EdgeS005G011082P08LogP4 q11EdgeS005G011082P08LogP5 q11EdgeS005G011082P08LogP4_exact hBridge19
theorem q11EdgeS005G011082P08LogP6_exact : (q11EdgeS005G011082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G011082P08LogP6 := by
  have hBridge1 : q11EdgeS005G011082P08LogP6 = N3.frac (507610313373200695992427638132809197097794900859498737140916703139575587188550281158062206450048859215607010320734147406343147391868881) (426511972925361476814989971642678491879961980713378674161704347653375678382326925127825142774250650021649329860198408207982369781749843994140625) := by simp only [q11EdgeS005G011082P08LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G011082P08LogP5 = N3.frac (17972508502552296559637017720584057069735517321680688298575875737589875335385561052584037302681144706501679801401) (491597149389270233588458379105503325667910921235056664136604380426771647490531268161819755957979145068895207348134765625) := by simp only [q11EdgeS005G011082P08LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G011082P08LogY = N3.frac (-168058649691) (931452978085) := by simp only [q11EdgeS005G011082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (931452978085 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (931452978085 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (867604650383415490267225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-168058649691 : Int) * (-168058649691 : Int) * (867604650383415490267225 : Int) = (28243709735962254395481 : Int) * 931452978085 * 931452978085 := by decide +kernel
  have hBridge8 : (q11EdgeS005G011082P08LogY * q11EdgeS005G011082P08LogY) = N3.frac (28243709735962254395481) (867604650383415490267225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082P08LogY ^ 2) = (q11EdgeS005G011082P08LogY * q11EdgeS005G011082P08LogY) := pow_two q11EdgeS005G011082P08LogY
  have hBridge10 : (q11EdgeS005G011082P08LogY ^ 2) = N3.frac (28243709735962254395481) (867604650383415490267225) := hBridge9.trans hBridge8
  have hInt11 : (491597149389270233588458379105503325667910921235056664136604380426771647490531268161819755957979145068895207348134765625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (867604650383415490267225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (426511972925361476814989971642678491879961980713378674161704347653375678382326925127825142774250650021649329860198408207982369781749843994140625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (17972508502552296559637017720584057069735517321680688298575875737589875335385561052584037302681144706501679801401 : Int) * (28243709735962254395481 : Int) * (426511972925361476814989971642678491879961980713378674161704347653375678382326925127825142774250650021649329860198408207982369781749843994140625 : Int) = (507610313373200695992427638132809197097794900859498737140916703139575587188550281158062206450048859215607010320734147406343147391868881 : Int) * 491597149389270233588458379105503325667910921235056664136604380426771647490531268161819755957979145068895207348134765625 * 867604650383415490267225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G011082P08LogP5 * (q11EdgeS005G011082P08LogY ^ 2)) = N3.frac (507610313373200695992427638132809197097794900859498737140916703139575587188550281158062206450048859215607010320734147406343147391868881) (426511972925361476814989971642678491879961980713378674161704347653375678382326925127825142774250650021649329860198408207982369781749843994140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (426511972925361476814989971642678491879961980713378674161704347653375678382326925127825142774250650021649329860198408207982369781749843994140625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (426511972925361476814989971642678491879961980713378674161704347653375678382326925127825142774250650021649329860198408207982369781749843994140625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (507610313373200695992427638132809197097794900859498737140916703139575587188550281158062206450048859215607010320734147406343147391868881 : Int) * 426511972925361476814989971642678491879961980713378674161704347653375678382326925127825142774250650021649329860198408207982369781749843994140625 = (507610313373200695992427638132809197097794900859498737140916703139575587188550281158062206450048859215607010320734147406343147391868881 : Int) * 426511972925361476814989971642678491879961980713378674161704347653375678382326925127825142774250650021649329860198408207982369781749843994140625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G011082P08LogP5 * (q11EdgeS005G011082P08LogY ^ 2)) = q11EdgeS005G011082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082P08LogY ^ 2) 5 q11EdgeS005G011082P08LogP5 q11EdgeS005G011082P08LogP6 q11EdgeS005G011082P08LogP5_exact hBridge19
def q11EdgeS005G011082P08LogPositive : QI := ⟨((360970223289 : Rat) / 1099511627776), ((90242556067 : Rat) / 274877906944)⟩
theorem q11EdgeS005G011082P08LogPositive_exact : logPos q11EdgeS005G011082P08LogArgument q11EdgeS005G011082P08LogK = q11EdgeS005G011082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G011082P08LogArgument q11EdgeS005G011082P08LogK q11EdgeS005G011082P08LogDown q11EdgeS005G011082P08LogUp q11EdgeS005G011082P08LogY q11EdgeS005G011082P08LogH0 q11EdgeS005G011082P08LogP6 q11EdgeS005G011082P08LogPositive
    q11EdgeS005G011082P08LogDown_exact q11EdgeS005G011082P08LogUp_exact q11EdgeS005G011082P08LogY_exact q11EdgeS005G011082P08LogH0_exact q11EdgeS005G011082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G011082P08LogDown = N3.frac (381697164197) (549755813888) := by simp only [q11EdgeS005G011082P08LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G011082P08LogUp = N3.frac (763394328395) (1099511627776) := by simp only [q11EdgeS005G011082P08LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G011082P08LogY = N3.frac (-168058649691) (931452978085) := by simp only [q11EdgeS005G011082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G011082P08LogH0 = N3.frac (5467420833968407399478044089849635074679608538169891185510786293573549458152959116920519968962347756323500759426960472676) (5407568643281972569473042170160536582347020133585623305502648184694488122395843949780017315537770595757847280829482421875) := by simp only [q11EdgeS005G011082P08LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G011082P08LogP6 = N3.frac (507610313373200695992427638132809197097794900859498737140916703139575587188550281158062206450048859215607010320734147406343147391868881) (426511972925361476814989971642678491879961980713378674161704347653375678382326925127825142774250650021649329860198408207982369781749843994140625) := by simp only [q11EdgeS005G011082P08LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (381697164197 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G011082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (931452978085 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-168058649691 : Int) * 1 < (0 : Int) * 931452978085 := by decide +kernel
  have hBridge16 : q11EdgeS005G011082P08LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G011082P08LogY) = N3.frac (168058649691) (931452978085) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-168058649691) (931452978085))
  have hInt18 : (931452978085 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (5407568643281972569473042170160536582347020133585623305502648184694488122395843949780017315537770595757847280829482421875 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (5036895916984056378228944688520823122168719742353783357251423419487700077490268832249526309180523564720191517237240730924627099609375 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-168058649691 : Int) * (5467420833968407399478044089849635074679608538169891185510786293573549458152959116920519968962347756323500759426960472676 : Int) * (5036895916984056378228944688520823122168719742353783357251423419487700077490268832249526309180523564720191517237240730924627099609375 : Int) = (-918847362649171652510052907941892749879766955377306344989345928613641432931191020125590376153413394348891044199308015978359661343116 : Int) * 931452978085 * 5407568643281972569473042170160536582347020133585623305502648184694488122395843949780017315537770595757847280829482421875 := by decide +kernel
  have hBridge22 : (q11EdgeS005G011082P08LogY * q11EdgeS005G011082P08LogH0) = N3.frac (-918847362649171652510052907941892749879766955377306344989345928613641432931191020125590376153413394348891044199308015978359661343116) (5036895916984056378228944688520823122168719742353783357251423419487700077490268832249526309180523564720191517237240730924627099609375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (5036895916984056378228944688520823122168719742353783357251423419487700077490268832249526309180523564720191517237240730924627099609375 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (5036895916984056378228944688520823122168719742353783357251423419487700077490268832249526309180523564720191517237240730924627099609375 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-918847362649171652510052907941892749879766955377306344989345928613641432931191020125590376153413394348891044199308015978359661343116 : Int) * (5036895916984056378228944688520823122168719742353783357251423419487700077490268832249526309180523564720191517237240730924627099609375 : Int) = (-1837694725298343305020105815883785499759533910754612689978691857227282865862382040251180752306826788697782088398616031956719322686232 : Int) * 1 * 5036895916984056378228944688520823122168719742353783357251423419487700077490268832249526309180523564720191517237240730924627099609375 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G011082P08LogY * q11EdgeS005G011082P08LogH0)) = N3.frac (-1837694725298343305020105815883785499759533910754612689978691857227282865862382040251180752306826788697782088398616031956719322686232) (5036895916984056378228944688520823122168719742353783357251423419487700077490268832249526309180523564720191517237240730924627099609375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (931452978085 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (426511972925361476814989971642678491879961980713378674161704347653375678382326925127825142774250650021649329860198408207982369781749843994140625 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (397275847370236837004456089655982580747767077272051898850248355481028956932525569642393548536216086816912338021826324034301686402386603670826436446533203125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (168058649691 : Int) * (507610313373200695992427638132809197097794900859498737140916703139575587188550281158062206450048859215607010320734147406343147391868881 : Int) * (397275847370236837004456089655982580747767077272051898850248355481028956932525569642393548536216086816912338021826324034301686402386603670826436446533203125 : Int) = (85308303834725468315228784025628294188801287112112573075022211115544573485736199267282334154175281920749875587416081632904179238868472573783165771 : Int) * 931452978085 * 426511972925361476814989971642678491879961980713378674161704347653375678382326925127825142774250650021649329860198408207982369781749843994140625 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G011082P08LogY) * q11EdgeS005G011082P08LogP6) = N3.frac (85308303834725468315228784025628294188801287112112573075022211115544573485736199267282334154175281920749875587416081632904179238868472573783165771) (397275847370236837004456089655982580747767077272051898850248355481028956932525569642393548536216086816912338021826324034301686402386603670826436446533203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (931452978085 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (931452978085 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (867604650383415490267225 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-168058649691 : Int) * (-168058649691 : Int) * (867604650383415490267225 : Int) = (28243709735962254395481 : Int) * 931452978085 * 931452978085 := by decide +kernel
  have hBridge37 : (q11EdgeS005G011082P08LogY * q11EdgeS005G011082P08LogY) = N3.frac (28243709735962254395481) (867604650383415490267225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G011082P08LogY ^ 2) = (q11EdgeS005G011082P08LogY * q11EdgeS005G011082P08LogY) := pow_two q11EdgeS005G011082P08LogY
  have hBridge39 : (q11EdgeS005G011082P08LogY ^ 2) = N3.frac (28243709735962254395481) (867604650383415490267225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (867604650383415490267225 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (867604650383415490267225 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 867604650383415490267225 - (28243709735962254395481 : Int) * 1) * (867604650383415490267225 : Int) = (839360940647453235871744 : Int) * 1 * 867604650383415490267225 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G011082P08LogY ^ 2)) = N3.frac (839360940647453235871744) (867604650383415490267225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (397275847370236837004456089655982580747767077272051898850248355481028956932525569642393548536216086816912338021826324034301686402386603670826436446533203125 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (867604650383415490267225 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (384343063165732189713067735338809850727178081399951241464189322721751052342378473015306870021799994361160184793669344088493679926452197578401382400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (839360940647453235871744 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (85308303834725468315228784025628294188801287112112573075022211115544573485736199267282334154175281920749875587416081632904179238868472573783165771 : Int) * 867604650383415490267225 * (384343063165732189713067735338809850727178081399951241464189322721751052342378473015306870021799994361160184793669344088493679926452197578401382400000000000 : Int) = (85308303834725468315228784025628294188801287112112573075022211115544573485736199267282334154175281920749875587416081632904179238868472573783165771 : Int) * 397275847370236837004456089655982580747767077272051898850248355481028956932525569642393548536216086816912338021826324034301686402386603670826436446533203125 * (839360940647453235871744 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G011082P08LogY) * q11EdgeS005G011082P08LogP6) / ((1 : Rat) - (q11EdgeS005G011082P08LogY ^ 2))) = N3.frac (85308303834725468315228784025628294188801287112112573075022211115544573485736199267282334154175281920749875587416081632904179238868472573783165771) (384343063165732189713067735338809850727178081399951241464189322721751052342378473015306870021799994361160184793669344088493679926452197578401382400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (384343063165732189713067735338809850727178081399951241464189322721751052342378473015306870021799994361160184793669344088493679926452197578401382400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (192171531582866094856533867669404925363589040699975620732094661360875526171189236507653435010899997180580092396834672044246839963226098789200691200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (85308303834725468315228784025628294188801287112112573075022211115544573485736199267282334154175281920749875587416081632904179238868472573783165771 : Int) * (192171531582866094856533867669404925363589040699975620732094661360875526171189236507653435010899997180580092396834672044246839963226098789200691200000000000 : Int) = (85308303834725468315228784025628294188801287112112573075022211115544573485736199267282334154175281920749875587416081632904179238868472573783165771 : Int) * 1 * 384343063165732189713067735338809850727178081399951241464189322721751052342378473015306870021799994361160184793669344088493679926452197578401382400000000000 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G011082P08LogY) * q11EdgeS005G011082P08LogP6) / ((1 : Rat) - (q11EdgeS005G011082P08LogY ^ 2)))) = N3.frac (85308303834725468315228784025628294188801287112112573075022211115544573485736199267282334154175281920749875587416081632904179238868472573783165771) (192171531582866094856533867669404925363589040699975620732094661360875526171189236507653435010899997180580092396834672044246839963226098789200691200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G011082P08LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G011082P08LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G011082P08LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G011082P08LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((763394328395 : Int) * 549755813888 - (381697164197 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge71 : (q11EdgeS005G011082P08LogUp - q11EdgeS005G011082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (763394328394 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (381697164197 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 549755813888 * (763394328394 : Int) = (1 : Int) * 1099511627776 * (381697164197 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G011082P08LogUp - q11EdgeS005G011082P08LogDown) / q11EdgeS005G011082P08LogDown) = N3.frac (1) (763394328394) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (5036895916984056378228944688520823122168719742353783357251423419487700077490268832249526309180523564720191517237240730924627099609375 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (192171531582866094856533867669404925363589040699975620732094661360875526171189236507653435010899997180580092396834672044246839963226098789200691200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (422777369482305408684374508872690835799895889539946365610608254993926157576616320316837557023979993797276203273036278497343047919097417336241520640000000000 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-1837694725298343305020105815883785499759533910754612689978691857227282865862382040251180752306826788697782088398616031956719322686232 : Int) * 192171531582866094856533867669404925363589040699975620732094661360875526171189236507653435010899997180580092396834672044246839963226098789200691200000000000 - (85308303834725468315228784025628294188801287112112573075022211115544573485736199267282334154175281920749875587416081632904179238868472573783165771 : Int) * 5036895916984056378228944688520823122168719742353783357251423419487700077490268832249526309180523564720191517237240730924627099609375) * (422777369482305408684374508872690835799895889539946365610608254993926157576616320316837557023979993797276203273036278497343047919097417336241520640000000000 : Int) = (-154248917512606329774719110304105261302807305967369279257557039169875179332087069277995608763124021311792198255592557275071503421217539945547452421953627557 : Int) * 5036895916984056378228944688520823122168719742353783357251423419487700077490268832249526309180523564720191517237240730924627099609375 * 192171531582866094856533867669404925363589040699975620732094661360875526171189236507653435010899997180580092396834672044246839963226098789200691200000000000 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G011082P08LogY * q11EdgeS005G011082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS005G011082P08LogY) * q11EdgeS005G011082P08LogP6) / ((1 : Rat) - (q11EdgeS005G011082P08LogY ^ 2))))) = N3.frac (-154248917512606329774719110304105261302807305967369279257557039169875179332087069277995608763124021311792198255592557275071503421217539945547452421953627557) (422777369482305408684374508872690835799895889539946365610608254993926157576616320316837557023979993797276203273036278497343047919097417336241520640000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G011082P08LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (422777369482305408684374508872690835799895889539946365610608254993926157576616320316837557023979993797276203273036278497343047919097417336241520640000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (20643426244253193783416724066049357216791791481442693633330481200875300662920718765470583839061523134632627112941224536003078511674678580871168000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-154248917512606329774719110304105261302807305967369279257557039169875179332087069277995608763124021311792198255592557275071503421217539945547452421953627557 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 422777369482305408684374508872690835799895889539946365610608254993926157576616320316837557023979993797276203273036278497343047919097417336241520640000000000) * (20643426244253193783416724066049357216791791481442693633330481200875300662920718765470583839061523134632627112941224536003078511674678580871168000000000000000000000 : Int) = (6777247272881051226702999304548344424197258597372513963941248649282338935572684807201434314933617827535456691399066094559948966443878896767789587025464152617548431 : Int) * 422777369482305408684374508872690835799895889539946365610608254993926157576616320316837557023979993797276203273036278497343047919097417336241520640000000000 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G011082P08LogY * q11EdgeS005G011082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS005G011082P08LogY) * q11EdgeS005G011082P08LogP6) / ((1 : Rat) - (q11EdgeS005G011082P08LogY ^ 2))))) + ((q11EdgeS005G011082P08LogK : Rat) * L2.lo)) = N3.frac (6777247272881051226702999304548344424197258597372513963941248649282338935572684807201434314933617827535456691399066094559948966443878896767789587025464152617548431) (20643426244253193783416724066049357216791791481442693633330481200875300662920718765470583839061523134632627112941224536003078511674678580871168000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (5036895916984056378228944688520823122168719742353783357251423419487700077490268832249526309180523564720191517237240730924627099609375 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (192171531582866094856533867669404925363589040699975620732094661360875526171189236507653435010899997180580092396834672044246839963226098789200691200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (2113886847411527043421872544363454178999479447699731828053041274969630787883081601584187785119899968986381016365181392486715239595487086681207603200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-1837694725298343305020105815883785499759533910754612689978691857227282865862382040251180752306826788697782088398616031956719322686232 : Int) * 192171531582866094856533867669404925363589040699975620732094661360875526171189236507653435010899997180580092396834672044246839963226098789200691200000000000 + (85308303834725468315228784025628294188801287112112573075022211115544573485736199267282334154175281920749875587416081632904179238868472573783165771 : Int) * 5036895916984056378228944688520823122168719742353783357251423419487700077490268832249526309180523564720191517237240730924627099609375) * (2113886847411527043421872544363454178999479447699731828053041274969630787883081601584187785119899968986381016365181392486715239595487086681207603200000000000 : Int) = (-771244585686248964509635248585493057950214057683218079821308588198887252118454729703781659935408755167104789021465523452203721182195756472630865486538490823 : Int) * 5036895916984056378228944688520823122168719742353783357251423419487700077490268832249526309180523564720191517237240730924627099609375 * 192171531582866094856533867669404925363589040699975620732094661360875526171189236507653435010899997180580092396834672044246839963226098789200691200000000000 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G011082P08LogY * q11EdgeS005G011082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G011082P08LogY) * q11EdgeS005G011082P08LogP6) / ((1 : Rat) - (q11EdgeS005G011082P08LogY ^ 2))))) = N3.frac (-771244585686248964509635248585493057950214057683218079821308588198887252118454729703781659935408755167104789021465523452203721182195756472630865486538490823) (2113886847411527043421872544363454178999479447699731828053041274969630787883081601584187785119899968986381016365181392486715239595487086681207603200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (2113886847411527043421872544363454178999479447699731828053041274969630787883081601584187785119899968986381016365181392486715239595487086681207603200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (763394328394 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (2113886847411527043421872544363454178999479447699731828053041274969630787883081601584187785119899968986381016365181392486715239595487086681207603200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-771244585686248964509635248585493057950214057683218079821308588198887252118454729703781659935408755167104789021465523452203721182195756472630865486538490823 : Int) * 763394328394 + (1 : Int) * 2113886847411527043421872544363454178999479447699731828053041274969630787883081601584187785119899968986381016365181392486715239595487086681207603200000000000) * (2113886847411527043421872544363454178999479447699731828053041274969630787883081601584187785119899968986381016365181392486715239595487086681207603200000000000 : Int) = (-771244585683479901695324534588960126898976957916854526043695910364485466769827765107675756525135497489098781562824811521657728322982904090702212686538490823 : Int) * 2113886847411527043421872544363454178999479447699731828053041274969630787883081601584187785119899968986381016365181392486715239595487086681207603200000000000 * 763394328394 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G011082P08LogY * q11EdgeS005G011082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G011082P08LogY) * q11EdgeS005G011082P08LogP6) / ((1 : Rat) - (q11EdgeS005G011082P08LogY ^ 2))))) + ((q11EdgeS005G011082P08LogUp - q11EdgeS005G011082P08LogDown) / q11EdgeS005G011082P08LogDown)) = N3.frac (-771244585683479901695324534588960126898976957916854526043695910364485466769827765107675756525135497489098781562824811521657728322982904090702212686538490823) (2113886847411527043421872544363454178999479447699731828053041274969630787883081601584187785119899968986381016365181392486715239595487086681207603200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G011082P08LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (2113886847411527043421872544363454178999479447699731828053041274969630787883081601584187785119899968986381016365181392486715239595487086681207603200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (20643426244253193783416724066049357216791791481442693633330481200875300662920718765470583839061523134632627112941224536003078511674678580871168000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-771244585683479901695324534588960126898976957916854526043695910364485466769827765107675756525135497489098781562824811521657728322982904090702212686538490823 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 2113886847411527043421872544363454178999479447699731828053041274969630787883081601584187785119899968986381016365181392486715239595487086681207603200000000000) * (20643426244253193783416724066049357216791791481442693633330481200875300662920718765470583839061523134632627112941224536003078511674678580871168000000000000000000000 : Int) = (6777247291236048757761445630514923590783991453469733929010474869327164733606479949362292889917677306748800416987521903375243593391827891196713070060865852311700849 : Int) * 2113886847411527043421872544363454178999479447699731828053041274969630787883081601584187785119899968986381016365181392486715239595487086681207603200000000000 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G011082P08LogY * q11EdgeS005G011082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G011082P08LogY) * q11EdgeS005G011082P08LogP6) / ((1 : Rat) - (q11EdgeS005G011082P08LogY ^ 2))))) + ((q11EdgeS005G011082P08LogUp - q11EdgeS005G011082P08LogDown) / q11EdgeS005G011082P08LogDown)) + ((q11EdgeS005G011082P08LogK : Rat) * L2.hi)) = N3.frac (6777247291236048757761445630514923590783991453469733929010474869327164733606479949362292889917677306748800416987521903375243593391827891196713070060865852311700849) (20643426244253193783416724066049357216791791481442693633330481200875300662920718765470583839061523134632627112941224536003078511674678580871168000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (20643426244253193783416724066049357216791791481442693633330481200875300662920718765470583839061523134632627112941224536003078511674678580871168000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (360970223289 : Int) * 20643426244253193783416724066049357216791791481442693633330481200875300662920718765470583839061523134632627112941224536003078511674678580871168000000000000000000000 ≤ (6777247272881051226702999304548344424197258597372513963941248649282338935572684807201434314933617827535456691399066094559948966443878896767789587025464152617548431 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (6777247272881051226702999304548344424197258597372513963941248649282338935572684807201434314933617827535456691399066094559948966443878896767789587025464152617548431 : Int) * 1099511627776 < ((360970223289 : Int)+1) * 20643426244253193783416724066049357216791791481442693633330481200875300662920718765470583839061523134632627112941224536003078511674678580871168000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G011082P08LogY * q11EdgeS005G011082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS005G011082P08LogY) * q11EdgeS005G011082P08LogP6) / ((1 : Rat) - (q11EdgeS005G011082P08LogY ^ 2))))) + ((q11EdgeS005G011082P08LogK : Rat) * L2.lo))) = N3.frac (360970223289) 1099511627776 := root129_rdn_cert (360970223289 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (20643426244253193783416724066049357216791791481442693633330481200875300662920718765470583839061523134632627112941224536003078511674678580871168000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((360970224268 : Int)-1) * 20643426244253193783416724066049357216791791481442693633330481200875300662920718765470583839061523134632627112941224536003078511674678580871168000000000000000000000 < (6777247291236048757761445630514923590783991453469733929010474869327164733606479949362292889917677306748800416987521903375243593391827891196713070060865852311700849 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (6777247291236048757761445630514923590783991453469733929010474869327164733606479949362292889917677306748800416987521903375243593391827891196713070060865852311700849 : Int) * 1099511627776 ≤ (360970224268 : Int) * 20643426244253193783416724066049357216791791481442693633330481200875300662920718765470583839061523134632627112941224536003078511674678580871168000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G011082P08LogY * q11EdgeS005G011082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G011082P08LogY) * q11EdgeS005G011082P08LogP6) / ((1 : Rat) - (q11EdgeS005G011082P08LogY ^ 2))))) + ((q11EdgeS005G011082P08LogUp - q11EdgeS005G011082P08LogDown) / q11EdgeS005G011082P08LogDown)) + ((q11EdgeS005G011082P08LogK : Rat) * L2.hi))) = N3.frac (360970224268) 1099511627776 := root129_rup_cert (360970224268 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G011082P08LogPositive.lo = N3.frac (360970223289) (1099511627776) := by simp only [q11EdgeS005G011082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G011082P08LogPositive.hi = N3.frac (90242556067) (274877906944) := by simp only [q11EdgeS005G011082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (360970223289 : Int) * 1099511627776 = (360970223289 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G011082P08LogY * q11EdgeS005G011082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS005G011082P08LogY) * q11EdgeS005G011082P08LogP6) / ((1 : Rat) - (q11EdgeS005G011082P08LogY ^ 2))))) + ((q11EdgeS005G011082P08LogK : Rat) * L2.lo))) = q11EdgeS005G011082P08LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (360970224268 : Int) * 274877906944 = (90242556067 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G011082P08LogY * q11EdgeS005G011082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G011082P08LogY) * q11EdgeS005G011082P08LogP6) / ((1 : Rat) - (q11EdgeS005G011082P08LogY ^ 2))))) + ((q11EdgeS005G011082P08LogUp - q11EdgeS005G011082P08LogDown) / q11EdgeS005G011082P08LogDown)) + ((q11EdgeS005G011082P08LogK : Rat) * L2.hi))) = q11EdgeS005G011082P08LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G011082P08LogValue : QI := ⟨((360970223289 : Rat) / 1099511627776), ((90242556067 : Rat) / 274877906944)⟩
theorem q11EdgeS005G011082P08LogValue_exact : logI q11EdgeS005G011082P08LogArgument = q11EdgeS005G011082P08LogValue := by
  refine q11LogI082_exact q11EdgeS005G011082P08LogArgument q11EdgeS005G011082P08LogK q11EdgeS005G011082P08LogPositive q11EdgeS005G011082P08LogValue q11EdgeS005G011082P08LogK_exact q11EdgeS005G011082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G011082P08LogArgument = N3.frac (789205569003449049437939686628312349212801) (568343690507555038615793327924970025000000) := by simp only [q11EdgeS005G011082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (568343690507555038615793327924970025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 568343690507555038615793327924970025000000 < (789205569003449049437939686628312349212801 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G011082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G011082P08LogPositive.lo = N3.frac (360970223289) (1099511627776) := by simp only [q11EdgeS005G011082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G011082P08LogPositive.hi = N3.frac (90242556067) (274877906944) := by simp only [q11EdgeS005G011082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G011082P08LogValue.lo = N3.frac (360970223289) (1099511627776) := by simp only [q11EdgeS005G011082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G011082P08LogValue.hi = N3.frac (90242556067) (274877906944) := by simp only [q11EdgeS005G011082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (360970223289 : Int) * 1099511627776 = (360970223289 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G011082P08LogPositive.lo = q11EdgeS005G011082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (90242556067 : Int) * 274877906944 = (90242556067 : Int) * 274877906944 := by decide +kernel
  have hBridge20 : q11EdgeS005G011082P08LogPositive.hi = q11EdgeS005G011082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G011082P08AtanMagnitude : Rat := ((256653295997786126401 : Rat) / 850490831612500000000)
def q11EdgeS005G011082P08AtanReduced : Rat := ((256653295997786126401 : Rat) / 850490831612500000000)
def q11EdgeS005G011082P08AtanRatio : Rat := ((176122352378644505604 : Rat) / 3658616622447786126401)
def q11EdgeS005G011082P08AtanDown : Rat := ((52929452395 : Rat) / 1099511627776)
def q11EdgeS005G011082P08AtanUp : Rat := ((13232363099 : Rat) / 274877906944)
def q11EdgeS005G011082P08AtanIndex : Nat := 1
theorem q11EdgeS005G011082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G011082P08AtanArgument = q11EdgeS005G011082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS005G011082P08AtanArgument = N3.frac (-256653295997786126401) (850490831612500000000) := by simp only [q11EdgeS005G011082P08AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (850490831612500000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-256653295997786126401 : Int) * 1 < (0 : Int) * 850490831612500000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G011082P08AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G011082P08AtanArgument) = N3.frac (256653295997786126401) (850490831612500000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-256653295997786126401) (850490831612500000000))
  have hBridge8 : q11EdgeS005G011082P08AtanMagnitude = N3.frac (256653295997786126401) (850490831612500000000) := by simp only [q11EdgeS005G011082P08AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (850490831612500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (850490831612500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (256653295997786126401 : Int) * 850490831612500000000 = (256653295997786126401 : Int) * 850490831612500000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G011082P08AtanArgument) = q11EdgeS005G011082P08AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G011082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS005G011082P08AtanMagnitude = q11EdgeS005G011082P08AtanReduced := by
  have hBridge1 : q11EdgeS005G011082P08AtanMagnitude = N3.frac (256653295997786126401) (850490831612500000000) := by simp only [q11EdgeS005G011082P08AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (850490831612500000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (256653295997786126401 : Int) * 1 ≤ (1 : Int) * 850490831612500000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G011082P08AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G011082P08AtanReduced = N3.frac (256653295997786126401) (850490831612500000000) := by simp only [q11EdgeS005G011082P08AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (850490831612500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (850490831612500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (256653295997786126401 : Int) * 850490831612500000000 = (256653295997786126401 : Int) * 850490831612500000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G011082P08AtanMagnitude = q11EdgeS005G011082P08AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G011082P08AtanIndex_exact : atIdx q11EdgeS005G011082P08AtanReduced = q11EdgeS005G011082P08AtanIndex := by
  have hBridge1 : q11EdgeS005G011082P08AtanReduced = N3.frac (256653295997786126401) (850490831612500000000) := by simp only [q11EdgeS005G011082P08AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt12 : (1 : Int) * 850490831612500000000 ≤ (256653295997786126401 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G011082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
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
  have hInt24 : (256653295997786126401 : Int) * 8 < (3 : Int) * 850490831612500000000 := by decide +kernel
  have hBridge25 : q11EdgeS005G011082P08AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G011082P08AtanIndex]
theorem q11EdgeS005G011082P08AtanRatio_exact : (q11EdgeS005G011082P08AtanReduced - (q11EdgeS005G011082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS005G011082P08AtanReduced * ((q11EdgeS005G011082P08AtanIndex : Rat) / 4)) = q11EdgeS005G011082P08AtanRatio := by
  have hBridge1 : q11EdgeS005G011082P08AtanReduced = N3.frac (256653295997786126401) (850490831612500000000) := by simp only [q11EdgeS005G011082P08AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G011082P08AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G011082P08AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G011082P08AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G011082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (850490831612500000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (850490831612500000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((256653295997786126401 : Int) * 4 - (1 : Int) * 850490831612500000000) * (850490831612500000000 : Int) = (44030588094661126401 : Int) * 850490831612500000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G011082P08AtanReduced - ((q11EdgeS005G011082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (44030588094661126401) (850490831612500000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (850490831612500000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3401963326450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (256653295997786126401 : Int) * (1 : Int) * (3401963326450000000000 : Int) = (256653295997786126401 : Int) * 850490831612500000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G011082P08AtanReduced * ((q11EdgeS005G011082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (256653295997786126401) (3401963326450000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (3401963326450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3401963326450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 3401963326450000000000 + (256653295997786126401 : Int) * 1) * (3401963326450000000000 : Int) = (3658616622447786126401 : Int) * 1 * 3401963326450000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G011082P08AtanReduced * ((q11EdgeS005G011082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (3658616622447786126401) (3401963326450000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (850490831612500000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (3401963326450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3658616622447786126401 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3658616622447786126401 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (44030588094661126401 : Int) * 3401963326450000000000 * (3658616622447786126401 : Int) = (176122352378644505604 : Int) * 850490831612500000000 * (3658616622447786126401 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G011082P08AtanReduced - ((q11EdgeS005G011082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G011082P08AtanReduced * ((q11EdgeS005G011082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (176122352378644505604) (3658616622447786126401) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G011082P08AtanRatio = N3.frac (176122352378644505604) (3658616622447786126401) := by simp only [q11EdgeS005G011082P08AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (3658616622447786126401 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (3658616622447786126401 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (176122352378644505604 : Int) * 3658616622447786126401 = (176122352378644505604 : Int) * 3658616622447786126401 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G011082P08AtanReduced - ((q11EdgeS005G011082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G011082P08AtanReduced * ((q11EdgeS005G011082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G011082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G011082P08AtanDown_exact : rdn q11EdgeS005G011082P08AtanRatio = q11EdgeS005G011082P08AtanDown := by
  have hBridge1 : q11EdgeS005G011082P08AtanRatio = N3.frac (176122352378644505604) (3658616622447786126401) := by simp only [q11EdgeS005G011082P08AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (3658616622447786126401 : Nat) := by decide +kernel
  have hInt3 : (52929452395 : Int) * 3658616622447786126401 ≤ (176122352378644505604 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (176122352378644505604 : Int) * 1099511627776 < ((52929452395 : Int)+1) * 3658616622447786126401 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G011082P08AtanRatio) = N3.frac (52929452395) 1099511627776 := root129_rdn_cert (52929452395 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G011082P08AtanDown = N3.frac (52929452395) (1099511627776) := by simp only [q11EdgeS005G011082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (52929452395 : Int) * 1099511627776 = (52929452395 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G011082P08AtanRatio) = q11EdgeS005G011082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G011082P08AtanUp_exact : rup q11EdgeS005G011082P08AtanRatio = q11EdgeS005G011082P08AtanUp := by
  have hBridge1 : q11EdgeS005G011082P08AtanRatio = N3.frac (176122352378644505604) (3658616622447786126401) := by simp only [q11EdgeS005G011082P08AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (3658616622447786126401 : Nat) := by decide +kernel
  have hInt3 : ((52929452396 : Int)-1) * 3658616622447786126401 < (176122352378644505604 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (176122352378644505604 : Int) * 1099511627776 ≤ (52929452396 : Int) * 3658616622447786126401 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G011082P08AtanRatio) = N3.frac (52929452396) 1099511627776 := root129_rup_cert (52929452396 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G011082P08AtanUp = N3.frac (13232363099) (274877906944) := by simp only [q11EdgeS005G011082P08AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (52929452396 : Int) * 274877906944 = (13232363099 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G011082P08AtanRatio) = q11EdgeS005G011082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G011082P08AtanH0 : Rat := ((1788118774509142377358659382574003145332176677393729193061639368445574306748843240009372788601413755264667578356082788408793 : Rat) / (693 * 2 ^ 400))
def q11EdgeS005G011082P08AtanH1 : Rat := ((492728086920106309442992527645573685503509196355225839478341328410160149757903653140963547834624991 : Rat) / (693 * 2 ^ 320))
def q11EdgeS005G011082P08AtanH2 : Rat := ((1222401916050621891858714561493011795651328192696729924853721007244524034893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G011082P08AtanH3 : Rat := ((144428370010048036634707442473985032063871431533199 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G011082P08AtanH4 : Rat := ((13272970273383409780643711 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G011082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G011082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G011082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G011082P08AtanP1 : Rat := ((2801526930834571236025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G011082P08AtanP2 : Rat := ((7848553144191372486151356454500296257800625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G011082P08AtanP3 : Rat := ((21987933001538479792169770948220414410669347429932599654267515625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G011082P08AtanP4 : Rat := ((61599786457196278991753273750121737404147703679332505248518141223536809431162250390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G011082P08AtanP5 : Rat := ((172573460693494077813648398640806408571587370934910121899415884383497106388241646537788913492074445322265625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G011082P08AtanP6 : Rat := ((483469197680144981186532616540548624198304586926380810488224451626012526479187683313602658280910555538762045924700752109619140625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G011082P08AtanH6_exact : hsum (-q11EdgeS005G011082P08AtanDown ^ 2) 6 0 = q11EdgeS005G011082P08AtanH6 := by
  have hBridge1 : q11EdgeS005G011082P08AtanDown = N3.frac (52929452395) (1099511627776) := by simp only [q11EdgeS005G011082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (52929452395 : Int) * (52929452395 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2801526930834571236025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G011082P08AtanDown * q11EdgeS005G011082P08AtanDown) = N3.frac (2801526930834571236025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082P08AtanDown ^ 2) = (q11EdgeS005G011082P08AtanDown * q11EdgeS005G011082P08AtanDown) := pow_two q11EdgeS005G011082P08AtanDown
  have hBridge8 : (q11EdgeS005G011082P08AtanDown ^ 2) = N3.frac (2801526930834571236025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G011082P08AtanDown ^ 2)) = N3.frac (-2801526930834571236025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2801526930834571236025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G011082P08AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G011082P08AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G011082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G011082P08AtanH5_exact : hsum (-q11EdgeS005G011082P08AtanDown ^ 2) 5 1 = q11EdgeS005G011082P08AtanH5 := by
  have hBridge1 : q11EdgeS005G011082P08AtanDown = N3.frac (52929452395) (1099511627776) := by simp only [q11EdgeS005G011082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (52929452395 : Int) * (52929452395 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2801526930834571236025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G011082P08AtanDown * q11EdgeS005G011082P08AtanDown) = N3.frac (2801526930834571236025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082P08AtanDown ^ 2) = (q11EdgeS005G011082P08AtanDown * q11EdgeS005G011082P08AtanDown) := pow_two q11EdgeS005G011082P08AtanDown
  have hBridge8 : (q11EdgeS005G011082P08AtanDown ^ 2) = N3.frac (2801526930834571236025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G011082P08AtanDown ^ 2)) = N3.frac (-2801526930834571236025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2801526930834571236025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G011082P08AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G011082P08AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G011082P08AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G011082P08AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-2801526930834571236025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G011082P08AtanDown ^ 2)) * q11EdgeS005G011082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G011082P08AtanDown ^ 2)) * q11EdgeS005G011082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G011082P08AtanDown ^ 2)) * q11EdgeS005G011082P08AtanH6)) = q11EdgeS005G011082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G011082P08AtanDown ^ 2) 5 0 q11EdgeS005G011082P08AtanH6 q11EdgeS005G011082P08AtanH5 q11EdgeS005G011082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_25512c1c98bc2a22 : q11EdgeS005G011082P08AtanH4 = N3.frac (13272970273383409780643711) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G011082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082P08AtanH4_exact : hsum (-q11EdgeS005G011082P08AtanDown ^ 2) 4 2 = q11EdgeS005G011082P08AtanH4 := by
  have hBridge1 : q11EdgeS005G011082P08AtanDown = N3.frac (52929452395) (1099511627776) := by simp only [q11EdgeS005G011082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (52929452395 : Int) * (52929452395 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2801526930834571236025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G011082P08AtanDown * q11EdgeS005G011082P08AtanDown) = N3.frac (2801526930834571236025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082P08AtanDown ^ 2) = (q11EdgeS005G011082P08AtanDown * q11EdgeS005G011082P08AtanDown) := pow_two q11EdgeS005G011082P08AtanDown
  have hBridge8 : (q11EdgeS005G011082P08AtanDown ^ 2) = N3.frac (2801526930834571236025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G011082P08AtanDown ^ 2)) = N3.frac (-2801526930834571236025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2801526930834571236025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G011082P08AtanH4 = N3.frac (13272970273383409780643711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_25512c1c98bc2a22
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G011082P08AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G011082P08AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2801526930834571236025 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-2801526930834571236025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G011082P08AtanDown ^ 2)) * q11EdgeS005G011082P08AtanH5) = N3.frac (-2801526930834571236025) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-2801526930834571236025 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13272970273383409780643711 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G011082P08AtanDown ^ 2)) * q11EdgeS005G011082P08AtanH5)) = N3.frac (13272970273383409780643711) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13272970273383409780643711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13272970273383409780643711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G011082P08AtanDown ^ 2)) * q11EdgeS005G011082P08AtanH5)) = q11EdgeS005G011082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G011082P08AtanDown ^ 2) 4 1 q11EdgeS005G011082P08AtanH5 q11EdgeS005G011082P08AtanH4 q11EdgeS005G011082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_dd86bc9591a3c3e6 : q11EdgeS005G011082P08AtanH3 = N3.frac (144428370010048036634707442473985032063871431533199) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G011082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082P08AtanH3_exact : hsum (-q11EdgeS005G011082P08AtanDown ^ 2) 3 3 = q11EdgeS005G011082P08AtanH3 := by
  have hBridge1 : q11EdgeS005G011082P08AtanDown = N3.frac (52929452395) (1099511627776) := by simp only [q11EdgeS005G011082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (52929452395 : Int) * (52929452395 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2801526930834571236025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G011082P08AtanDown * q11EdgeS005G011082P08AtanDown) = N3.frac (2801526930834571236025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082P08AtanDown ^ 2) = (q11EdgeS005G011082P08AtanDown * q11EdgeS005G011082P08AtanDown) := pow_two q11EdgeS005G011082P08AtanDown
  have hBridge8 : (q11EdgeS005G011082P08AtanDown ^ 2) = N3.frac (2801526930834571236025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G011082P08AtanDown ^ 2)) = N3.frac (-2801526930834571236025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2801526930834571236025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G011082P08AtanH3 = N3.frac (144428370010048036634707442473985032063871431533199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_dd86bc9591a3c3e6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G011082P08AtanH4 = N3.frac (13272970273383409780643711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_25512c1c98bc2a22
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2801526930834571236025 : Int) * (13272970273383409780643711 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-37184583673050323922479423560998126009412888775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G011082P08AtanDown ^ 2)) * q11EdgeS005G011082P08AtanH4) = N3.frac (-37184583673050323922479423560998126009412888775) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-37184583673050323922479423560998126009412888775 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144428370010048036634707442473985032063871431533199 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G011082P08AtanDown ^ 2)) * q11EdgeS005G011082P08AtanH4)) = N3.frac (144428370010048036634707442473985032063871431533199) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144428370010048036634707442473985032063871431533199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144428370010048036634707442473985032063871431533199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G011082P08AtanDown ^ 2)) * q11EdgeS005G011082P08AtanH4)) = q11EdgeS005G011082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G011082P08AtanDown ^ 2) 3 2 q11EdgeS005G011082P08AtanH4 q11EdgeS005G011082P08AtanH3 q11EdgeS005G011082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f84d20ab92e84cf7 : q11EdgeS005G011082P08AtanH2 = N3.frac (1222401916050621891858714561493011795651328192696729924853721007244524034893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G011082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082P08AtanH2_exact : hsum (-q11EdgeS005G011082P08AtanDown ^ 2) 2 4 = q11EdgeS005G011082P08AtanH2 := by
  have hBridge1 : q11EdgeS005G011082P08AtanDown = N3.frac (52929452395) (1099511627776) := by simp only [q11EdgeS005G011082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (52929452395 : Int) * (52929452395 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2801526930834571236025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G011082P08AtanDown * q11EdgeS005G011082P08AtanDown) = N3.frac (2801526930834571236025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082P08AtanDown ^ 2) = (q11EdgeS005G011082P08AtanDown * q11EdgeS005G011082P08AtanDown) := pow_two q11EdgeS005G011082P08AtanDown
  have hBridge8 : (q11EdgeS005G011082P08AtanDown ^ 2) = N3.frac (2801526930834571236025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G011082P08AtanDown ^ 2)) = N3.frac (-2801526930834571236025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2801526930834571236025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G011082P08AtanH2 = N3.frac (1222401916050621891858714561493011795651328192696729924853721007244524034893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f84d20ab92e84cf7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G011082P08AtanH3 = N3.frac (144428370010048036634707442473985032063871431533199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_dd86bc9591a3c3e6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2801526930834571236025 : Int) * (144428370010048036634707442473985032063871431533199 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-404619968159689708502121304366147163423629567614802624910418050252293975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G011082P08AtanDown ^ 2)) * q11EdgeS005G011082P08AtanH3) = N3.frac (-404619968159689708502121304366147163423629567614802624910418050252293975) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-404619968159689708502121304366147163423629567614802624910418050252293975 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1222401916050621891858714561493011795651328192696729924853721007244524034893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G011082P08AtanDown ^ 2)) * q11EdgeS005G011082P08AtanH3)) = N3.frac (1222401916050621891858714561493011795651328192696729924853721007244524034893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1222401916050621891858714561493011795651328192696729924853721007244524034893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1222401916050621891858714561493011795651328192696729924853721007244524034893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G011082P08AtanDown ^ 2)) * q11EdgeS005G011082P08AtanH3)) = q11EdgeS005G011082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G011082P08AtanDown ^ 2) 2 3 q11EdgeS005G011082P08AtanH3 q11EdgeS005G011082P08AtanH2 q11EdgeS005G011082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_3f9c056acc811017 : q11EdgeS005G011082P08AtanH1 = N3.frac (492728086920106309442992527645573685503509196355225839478341328410160149757903653140963547834624991) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G011082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082P08AtanH1_exact : hsum (-q11EdgeS005G011082P08AtanDown ^ 2) 1 5 = q11EdgeS005G011082P08AtanH1 := by
  have hBridge1 : q11EdgeS005G011082P08AtanDown = N3.frac (52929452395) (1099511627776) := by simp only [q11EdgeS005G011082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (52929452395 : Int) * (52929452395 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2801526930834571236025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G011082P08AtanDown * q11EdgeS005G011082P08AtanDown) = N3.frac (2801526930834571236025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082P08AtanDown ^ 2) = (q11EdgeS005G011082P08AtanDown * q11EdgeS005G011082P08AtanDown) := pow_two q11EdgeS005G011082P08AtanDown
  have hBridge8 : (q11EdgeS005G011082P08AtanDown ^ 2) = N3.frac (2801526930834571236025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G011082P08AtanDown ^ 2)) = N3.frac (-2801526930834571236025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2801526930834571236025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G011082P08AtanH1 = N3.frac (492728086920106309442992527645573685503509196355225839478341328410160149757903653140963547834624991) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3f9c056acc811017
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G011082P08AtanH2 = N3.frac (1222401916050621891858714561493011795651328192696729924853721007244524034893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f84d20ab92e84cf7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2801526930834571236025 : Int) * (1222401916050621891858714561493011795651328192696729924853721007244524034893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-684918377623919590257486479592852969715548309160950379425282996772606897424313914340694247724065 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G011082P08AtanDown ^ 2)) * q11EdgeS005G011082P08AtanH2) = N3.frac (-684918377623919590257486479592852969715548309160950379425282996772606897424313914340694247724065) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-684918377623919590257486479592852969715548309160950379425282996772606897424313914340694247724065 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (492728086920106309442992527645573685503509196355225839478341328410160149757903653140963547834624991 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G011082P08AtanDown ^ 2)) * q11EdgeS005G011082P08AtanH2)) = N3.frac (492728086920106309442992527645573685503509196355225839478341328410160149757903653140963547834624991) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (492728086920106309442992527645573685503509196355225839478341328410160149757903653140963547834624991 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (492728086920106309442992527645573685503509196355225839478341328410160149757903653140963547834624991 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G011082P08AtanDown ^ 2)) * q11EdgeS005G011082P08AtanH2)) = q11EdgeS005G011082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G011082P08AtanDown ^ 2) 1 4 q11EdgeS005G011082P08AtanH2 q11EdgeS005G011082P08AtanH1 q11EdgeS005G011082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_4fe9bdd4b42c3bc5 : q11EdgeS005G011082P08AtanH0 = N3.frac (1788118774509142377358659382574003145332176677393729193061639368445574306748843240009372788601413755264667578356082788408793) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G011082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082P08AtanH0_exact : hsum (-q11EdgeS005G011082P08AtanDown ^ 2) 0 6 = q11EdgeS005G011082P08AtanH0 := by
  have hBridge1 : q11EdgeS005G011082P08AtanDown = N3.frac (52929452395) (1099511627776) := by simp only [q11EdgeS005G011082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (52929452395 : Int) * (52929452395 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2801526930834571236025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G011082P08AtanDown * q11EdgeS005G011082P08AtanDown) = N3.frac (2801526930834571236025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082P08AtanDown ^ 2) = (q11EdgeS005G011082P08AtanDown * q11EdgeS005G011082P08AtanDown) := pow_two q11EdgeS005G011082P08AtanDown
  have hBridge8 : (q11EdgeS005G011082P08AtanDown ^ 2) = N3.frac (2801526930834571236025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G011082P08AtanDown ^ 2)) = N3.frac (-2801526930834571236025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2801526930834571236025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G011082P08AtanH0 = N3.frac (1788118774509142377358659382574003145332176677393729193061639368445574306748843240009372788601413755264667578356082788408793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4fe9bdd4b42c3bc5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G011082P08AtanH1 = N3.frac (492728086920106309442992527645573685503509196355225839478341328410160149757903653140963547834624991) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3f9c056acc811017
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2801526930834571236025 : Int) * (492728086920106309442992527645573685503509196355225839478341328410160149757903653140963547834624991 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-1380391005085275272892603624084083578309437036922701330007565637094495308827707868971441221721761920413319821031224500775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G011082P08AtanDown ^ 2)) * q11EdgeS005G011082P08AtanH1) = N3.frac (-1380391005085275272892603624084083578309437036922701330007565637094495308827707868971441221721761920413319821031224500775) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-1380391005085275272892603624084083578309437036922701330007565637094495308827707868971441221721761920413319821031224500775 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1788118774509142377358659382574003145332176677393729193061639368445574306748843240009372788601413755264667578356082788408793 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G011082P08AtanDown ^ 2)) * q11EdgeS005G011082P08AtanH1)) = N3.frac (1788118774509142377358659382574003145332176677393729193061639368445574306748843240009372788601413755264667578356082788408793) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1788118774509142377358659382574003145332176677393729193061639368445574306748843240009372788601413755264667578356082788408793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1788118774509142377358659382574003145332176677393729193061639368445574306748843240009372788601413755264667578356082788408793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G011082P08AtanDown ^ 2)) * q11EdgeS005G011082P08AtanH1)) = q11EdgeS005G011082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G011082P08AtanDown ^ 2) 0 5 q11EdgeS005G011082P08AtanH1 q11EdgeS005G011082P08AtanH0 q11EdgeS005G011082P08AtanH1_exact hBridge33
theorem q11EdgeS005G011082P08AtanP0_exact : (q11EdgeS005G011082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G011082P08AtanP0 := by
  have hBridge1 : q11EdgeS005G011082P08AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G011082P08AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G011082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_38cc40f1029fae12 : q11EdgeS005G011082P08AtanP1 = N3.frac (2801526930834571236025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G011082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082P08AtanP1_exact : (q11EdgeS005G011082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G011082P08AtanP1 := by
  have hBridge1 : q11EdgeS005G011082P08AtanP1 = N3.frac (2801526930834571236025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_38cc40f1029fae12
  have hBridge2 : q11EdgeS005G011082P08AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G011082P08AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G011082P08AtanDown = N3.frac (52929452395) (1099511627776) := by simp only [q11EdgeS005G011082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (52929452395 : Int) * (52929452395 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2801526930834571236025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G011082P08AtanDown * q11EdgeS005G011082P08AtanDown) = N3.frac (2801526930834571236025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082P08AtanDown ^ 2) = (q11EdgeS005G011082P08AtanDown * q11EdgeS005G011082P08AtanDown) := pow_two q11EdgeS005G011082P08AtanDown
  have hBridge10 : (q11EdgeS005G011082P08AtanDown ^ 2) = N3.frac (2801526930834571236025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2801526930834571236025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2801526930834571236025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G011082P08AtanP0 * (q11EdgeS005G011082P08AtanDown ^ 2)) = N3.frac (2801526930834571236025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2801526930834571236025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2801526930834571236025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G011082P08AtanP0 * (q11EdgeS005G011082P08AtanDown ^ 2)) = q11EdgeS005G011082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082P08AtanDown ^ 2) 0 q11EdgeS005G011082P08AtanP0 q11EdgeS005G011082P08AtanP1 q11EdgeS005G011082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_861acd9e372ea3f7 : q11EdgeS005G011082P08AtanP2 = N3.frac (7848553144191372486151356454500296257800625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G011082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082P08AtanP2_exact : (q11EdgeS005G011082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G011082P08AtanP2 := by
  have hBridge1 : q11EdgeS005G011082P08AtanP2 = N3.frac (7848553144191372486151356454500296257800625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_861acd9e372ea3f7
  have hBridge2 : q11EdgeS005G011082P08AtanP1 = N3.frac (2801526930834571236025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_38cc40f1029fae12
  have hBridge3 : q11EdgeS005G011082P08AtanDown = N3.frac (52929452395) (1099511627776) := by simp only [q11EdgeS005G011082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (52929452395 : Int) * (52929452395 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2801526930834571236025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G011082P08AtanDown * q11EdgeS005G011082P08AtanDown) = N3.frac (2801526930834571236025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082P08AtanDown ^ 2) = (q11EdgeS005G011082P08AtanDown * q11EdgeS005G011082P08AtanDown) := pow_two q11EdgeS005G011082P08AtanDown
  have hBridge10 : (q11EdgeS005G011082P08AtanDown ^ 2) = N3.frac (2801526930834571236025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2801526930834571236025 : Int) * (2801526930834571236025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (7848553144191372486151356454500296257800625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G011082P08AtanP1 * (q11EdgeS005G011082P08AtanDown ^ 2)) = N3.frac (7848553144191372486151356454500296257800625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7848553144191372486151356454500296257800625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (7848553144191372486151356454500296257800625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G011082P08AtanP1 * (q11EdgeS005G011082P08AtanDown ^ 2)) = q11EdgeS005G011082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082P08AtanDown ^ 2) 1 q11EdgeS005G011082P08AtanP1 q11EdgeS005G011082P08AtanP2 q11EdgeS005G011082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a2a5f91ee89bfd42 : q11EdgeS005G011082P08AtanP3 = N3.frac (21987933001538479792169770948220414410669347429932599654267515625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G011082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082P08AtanP3_exact : (q11EdgeS005G011082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G011082P08AtanP3 := by
  have hBridge1 : q11EdgeS005G011082P08AtanP3 = N3.frac (21987933001538479792169770948220414410669347429932599654267515625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a2a5f91ee89bfd42
  have hBridge2 : q11EdgeS005G011082P08AtanP2 = N3.frac (7848553144191372486151356454500296257800625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_861acd9e372ea3f7
  have hBridge3 : q11EdgeS005G011082P08AtanDown = N3.frac (52929452395) (1099511627776) := by simp only [q11EdgeS005G011082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (52929452395 : Int) * (52929452395 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2801526930834571236025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G011082P08AtanDown * q11EdgeS005G011082P08AtanDown) = N3.frac (2801526930834571236025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082P08AtanDown ^ 2) = (q11EdgeS005G011082P08AtanDown * q11EdgeS005G011082P08AtanDown) := pow_two q11EdgeS005G011082P08AtanDown
  have hBridge10 : (q11EdgeS005G011082P08AtanDown ^ 2) = N3.frac (2801526930834571236025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7848553144191372486151356454500296257800625 : Int) * (2801526930834571236025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (21987933001538479792169770948220414410669347429932599654267515625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G011082P08AtanP2 * (q11EdgeS005G011082P08AtanDown ^ 2)) = N3.frac (21987933001538479792169770948220414410669347429932599654267515625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21987933001538479792169770948220414410669347429932599654267515625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (21987933001538479792169770948220414410669347429932599654267515625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G011082P08AtanP2 * (q11EdgeS005G011082P08AtanDown ^ 2)) = q11EdgeS005G011082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082P08AtanDown ^ 2) 2 q11EdgeS005G011082P08AtanP2 q11EdgeS005G011082P08AtanP3 q11EdgeS005G011082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_018f246f2a8bda96 : q11EdgeS005G011082P08AtanP4 = N3.frac (61599786457196278991753273750121737404147703679332505248518141223536809431162250390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G011082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082P08AtanP4_exact : (q11EdgeS005G011082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G011082P08AtanP4 := by
  have hBridge1 : q11EdgeS005G011082P08AtanP4 = N3.frac (61599786457196278991753273750121737404147703679332505248518141223536809431162250390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_018f246f2a8bda96
  have hBridge2 : q11EdgeS005G011082P08AtanP3 = N3.frac (21987933001538479792169770948220414410669347429932599654267515625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a2a5f91ee89bfd42
  have hBridge3 : q11EdgeS005G011082P08AtanDown = N3.frac (52929452395) (1099511627776) := by simp only [q11EdgeS005G011082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (52929452395 : Int) * (52929452395 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2801526930834571236025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G011082P08AtanDown * q11EdgeS005G011082P08AtanDown) = N3.frac (2801526930834571236025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082P08AtanDown ^ 2) = (q11EdgeS005G011082P08AtanDown * q11EdgeS005G011082P08AtanDown) := pow_two q11EdgeS005G011082P08AtanDown
  have hBridge10 : (q11EdgeS005G011082P08AtanDown ^ 2) = N3.frac (2801526930834571236025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (21987933001538479792169770948220414410669347429932599654267515625 : Int) * (2801526930834571236025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (61599786457196278991753273750121737404147703679332505248518141223536809431162250390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G011082P08AtanP3 * (q11EdgeS005G011082P08AtanDown ^ 2)) = N3.frac (61599786457196278991753273750121737404147703679332505248518141223536809431162250390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (61599786457196278991753273750121737404147703679332505248518141223536809431162250390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (61599786457196278991753273750121737404147703679332505248518141223536809431162250390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G011082P08AtanP3 * (q11EdgeS005G011082P08AtanDown ^ 2)) = q11EdgeS005G011082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082P08AtanDown ^ 2) 3 q11EdgeS005G011082P08AtanP3 q11EdgeS005G011082P08AtanP4 q11EdgeS005G011082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_cfcc3f8df505a2f8 : q11EdgeS005G011082P08AtanP5 = N3.frac (172573460693494077813648398640806408571587370934910121899415884383497106388241646537788913492074445322265625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G011082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082P08AtanP5_exact : (q11EdgeS005G011082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G011082P08AtanP5 := by
  have hBridge1 : q11EdgeS005G011082P08AtanP5 = N3.frac (172573460693494077813648398640806408571587370934910121899415884383497106388241646537788913492074445322265625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cfcc3f8df505a2f8
  have hBridge2 : q11EdgeS005G011082P08AtanP4 = N3.frac (61599786457196278991753273750121737404147703679332505248518141223536809431162250390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_018f246f2a8bda96
  have hBridge3 : q11EdgeS005G011082P08AtanDown = N3.frac (52929452395) (1099511627776) := by simp only [q11EdgeS005G011082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (52929452395 : Int) * (52929452395 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2801526930834571236025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G011082P08AtanDown * q11EdgeS005G011082P08AtanDown) = N3.frac (2801526930834571236025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082P08AtanDown ^ 2) = (q11EdgeS005G011082P08AtanDown * q11EdgeS005G011082P08AtanDown) := pow_two q11EdgeS005G011082P08AtanDown
  have hBridge10 : (q11EdgeS005G011082P08AtanDown ^ 2) = N3.frac (2801526930834571236025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (61599786457196278991753273750121737404147703679332505248518141223536809431162250390625 : Int) * (2801526930834571236025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (172573460693494077813648398640806408571587370934910121899415884383497106388241646537788913492074445322265625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G011082P08AtanP4 * (q11EdgeS005G011082P08AtanDown ^ 2)) = N3.frac (172573460693494077813648398640806408571587370934910121899415884383497106388241646537788913492074445322265625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (172573460693494077813648398640806408571587370934910121899415884383497106388241646537788913492074445322265625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (172573460693494077813648398640806408571587370934910121899415884383497106388241646537788913492074445322265625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G011082P08AtanP4 * (q11EdgeS005G011082P08AtanDown ^ 2)) = q11EdgeS005G011082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082P08AtanDown ^ 2) 4 q11EdgeS005G011082P08AtanP4 q11EdgeS005G011082P08AtanP5 q11EdgeS005G011082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d30449a8afe41ef4 : q11EdgeS005G011082P08AtanP6 = N3.frac (483469197680144981186532616540548624198304586926380810488224451626012526479187683313602658280910555538762045924700752109619140625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G011082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082P08AtanP6_exact : (q11EdgeS005G011082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G011082P08AtanP6 := by
  have hBridge1 : q11EdgeS005G011082P08AtanP6 = N3.frac (483469197680144981186532616540548624198304586926380810488224451626012526479187683313602658280910555538762045924700752109619140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d30449a8afe41ef4
  have hBridge2 : q11EdgeS005G011082P08AtanP5 = N3.frac (172573460693494077813648398640806408571587370934910121899415884383497106388241646537788913492074445322265625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cfcc3f8df505a2f8
  have hBridge3 : q11EdgeS005G011082P08AtanDown = N3.frac (52929452395) (1099511627776) := by simp only [q11EdgeS005G011082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (52929452395 : Int) * (52929452395 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2801526930834571236025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G011082P08AtanDown * q11EdgeS005G011082P08AtanDown) = N3.frac (2801526930834571236025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082P08AtanDown ^ 2) = (q11EdgeS005G011082P08AtanDown * q11EdgeS005G011082P08AtanDown) := pow_two q11EdgeS005G011082P08AtanDown
  have hBridge10 : (q11EdgeS005G011082P08AtanDown ^ 2) = N3.frac (2801526930834571236025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (172573460693494077813648398640806408571587370934910121899415884383497106388241646537788913492074445322265625 : Int) * (2801526930834571236025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (483469197680144981186532616540548624198304586926380810488224451626012526479187683313602658280910555538762045924700752109619140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G011082P08AtanP5 * (q11EdgeS005G011082P08AtanDown ^ 2)) = N3.frac (483469197680144981186532616540548624198304586926380810488224451626012526479187683313602658280910555538762045924700752109619140625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (483469197680144981186532616540548624198304586926380810488224451626012526479187683313602658280910555538762045924700752109619140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (483469197680144981186532616540548624198304586926380810488224451626012526479187683313602658280910555538762045924700752109619140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G011082P08AtanP5 * (q11EdgeS005G011082P08AtanDown ^ 2)) = q11EdgeS005G011082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082P08AtanDown ^ 2) 5 q11EdgeS005G011082P08AtanP5 q11EdgeS005G011082P08AtanP6 q11EdgeS005G011082P08AtanP5_exact hBridge19
def q11EdgeS005G011082P08AtanSeries : QI := ⟨((1487430797463185310113026845140537961403585958201024472803652084221919913167407035579218969312844018588016841628995444389577691736431247414132586070275108675305 : Rat) / (9009 * 2 ^ 520)), ((1487430797491309178270230817074323181564090350274206169948974844694007353248570058668064602224532095184203352588096517497736715789989906008827319886962269839639 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS005G011082P08AtanShifted : QI := ⟨((4321469720898653248814079245242900916528321623158513204475551203133410083151709221497949259361660441457539785109830478562083424431294459286765501351058343013401483698286097149 : Rat) / (4295825958251953125 * 2 ^ 520)), ((4321469720912063754213329721152087223998059790145029188362128381655080652816854019963987100896712531134281695453868544088067943685447000277953152893043191230622495537616129283 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G011082P08AtanPositive : QI := ⟨((4321469720898653248814079245242900916528321623158513204475551203133410083151709221497949259361660441457539785109830478562083424431294459286765501351058343013401483698286097149 : Rat) / (4295825958251953125 * 2 ^ 520)), ((4321469720912063754213329721152087223998059790145029188362128381655080652816854019963987100896712531134281695453868544088067943685447000277953152893043191230622495537616129283 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G011082P08AtanValue : QI := ⟨((-322245512129 : Rat) / 1099511627776), ((-322245512127 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_9e3604d10b6ba124 : q11EdgeS005G011082P08AtanSeries.lo = N3.frac (1487430797463185310113026845140537961403585958201024472803652084221919913167407035579218969312844018588016841628995444389577691736431247414132586070275108675305) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G011082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_34681f176bf48d98 : q11EdgeS005G011082P08AtanSeries.hi = N3.frac (1487430797491309178270230817074323181564090350274206169948974844694007353248570058668064602224532095184203352588096517497736715789989906008827319886962269839639) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G011082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082P08AtanSeries_exact : atser q11EdgeS005G011082P08AtanRatio = q11EdgeS005G011082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G011082P08AtanRatio q11EdgeS005G011082P08AtanDown q11EdgeS005G011082P08AtanUp q11EdgeS005G011082P08AtanH0 q11EdgeS005G011082P08AtanP6 q11EdgeS005G011082P08AtanSeries
    q11EdgeS005G011082P08AtanDown_exact q11EdgeS005G011082P08AtanUp_exact q11EdgeS005G011082P08AtanH0_exact q11EdgeS005G011082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G011082P08AtanDown = N3.frac (52929452395) (1099511627776) := by simp only [q11EdgeS005G011082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G011082P08AtanUp = N3.frac (13232363099) (274877906944) := by simp only [q11EdgeS005G011082P08AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G011082P08AtanH0 = N3.frac (1788118774509142377358659382574003145332176677393729193061639368445574306748843240009372788601413755264667578356082788408793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4fe9bdd4b42c3bc5
  have hBridge7 : q11EdgeS005G011082P08AtanP6 = N3.frac (483469197680144981186532616540548624198304586926380810488224451626012526479187683313602658280910555538762045924700752109619140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d30449a8afe41ef4
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (52929452395 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G011082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (52929452395 : Int) * (1788118774509142377358659382574003145332176677393729193061639368445574306748843240009372788601413755264667578356082788408793 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (94644147551987390954682287630970792045439711907840661995677805252797890417498025493393656368086927988979403214098216307762066892909235 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G011082P08AtanDown * q11EdgeS005G011082P08AtanH0) = N3.frac (94644147551987390954682287630970792045439711907840661995677805252797890417498025493393656368086927988979403214098216307762066892909235) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (52929452395 : Int) * (483469197680144981186532616540548624198304586926380810488224451626012526479187683313602658280910555538762045924700752109619140625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (25589759883060078218410748742297757991686907673430012478377992820414010363953841442217667757424907786641909287004252213406782125291748046875 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G011082P08AtanDown * q11EdgeS005G011082P08AtanP6) = N3.frac (25589759883060078218410748742297757991686907673430012478377992820414010363953841442217667757424907786641909287004252213406782125291748046875) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (25589759883060078218410748742297757991686907673430012478377992820414010363953841442217667757424907786641909287004252213406782125291748046875 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (25589759883060078218410748742297757991686907673430012478377992820414010363953841442217667757424907786641909287004252213406782125291748046875 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G011082P08AtanDown * q11EdgeS005G011082P08AtanP6) / (13 : Rat)) = N3.frac (25589759883060078218410748742297757991686907673430012478377992820414010363953841442217667757424907786641909287004252213406782125291748046875) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((94644147551987390954682287630970792045439711907840661995677805252797890417498025493393656368086927988979403214098216307762066892909235 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (25589759883060078218410748742297757991686907673430012478377992820414010363953841442217667757424907786641909287004252213406782125291748046875 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (1487430797463185310113026845140537961403585958201024472803652084221919913167407035579218969312844018588016841628995444389577691736431247414132586070275108675305 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G011082P08AtanDown * q11EdgeS005G011082P08AtanH0) - ((q11EdgeS005G011082P08AtanDown * q11EdgeS005G011082P08AtanP6) / (13 : Rat))) = N3.frac (1487430797463185310113026845140537961403585958201024472803652084221919913167407035579218969312844018588016841628995444389577691736431247414132586070275108675305) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((94644147551987390954682287630970792045439711907840661995677805252797890417498025493393656368086927988979403214098216307762066892909235 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (25589759883060078218410748742297757991686907673430012478377992820414010363953841442217667757424907786641909287004252213406782125291748046875 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (1487430797463185345580434043061806372120883715025717049281706119595917208199305084673037333752868257501704353419917636675263963524324815195932611724637901644055 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G011082P08AtanDown * q11EdgeS005G011082P08AtanH0) + ((q11EdgeS005G011082P08AtanDown * q11EdgeS005G011082P08AtanP6) / (13 : Rat))) = N3.frac (1487430797463185345580434043061806372120883715025717049281706119595917208199305084673037333752868257501704353419917636675263963524324815195932611724637901644055) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((13232363099 : Int) * 1099511627776 - (52929452395 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G011082P08AtanUp - q11EdgeS005G011082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((1487430797463185345580434043061806372120883715025717049281706119595917208199305084673037333752868257501704353419917636675263963524324815195932611724637901644055 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (1487430797491309178270230817074323181564090350274206169948974844694007353248570058668064602224532095184203352588096517497736715789989906008827319886962269839639 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G011082P08AtanDown * q11EdgeS005G011082P08AtanH0) + ((q11EdgeS005G011082P08AtanDown * q11EdgeS005G011082P08AtanP6) / (13 : Rat))) + (q11EdgeS005G011082P08AtanUp - q11EdgeS005G011082P08AtanDown)) = N3.frac (1487430797491309178270230817074323181564090350274206169948974844694007353248570058668064602224532095184203352588096517497736715789989906008827319886962269839639) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G011082P08AtanSeries.lo = N3.frac (1487430797463185310113026845140537961403585958201024472803652084221919913167407035579218969312844018588016841628995444389577691736431247414132586070275108675305) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9e3604d10b6ba124
  have hBridge52 : q11EdgeS005G011082P08AtanSeries.hi = N3.frac (1487430797491309178270230817074323181564090350274206169948974844694007353248570058668064602224532095184203352588096517497736715789989906008827319886962269839639) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_34681f176bf48d98
  have hInt53 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (1487430797463185310113026845140537961403585958201024472803652084221919913167407035579218969312844018588016841628995444389577691736431247414132586070275108675305 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (1487430797463185310113026845140537961403585958201024472803652084221919913167407035579218969312844018588016841628995444389577691736431247414132586070275108675305 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G011082P08AtanDown * q11EdgeS005G011082P08AtanH0) - ((q11EdgeS005G011082P08AtanDown * q11EdgeS005G011082P08AtanP6) / (13 : Rat))) = q11EdgeS005G011082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (1487430797491309178270230817074323181564090350274206169948974844694007353248570058668064602224532095184203352588096517497736715789989906008827319886962269839639 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (1487430797491309178270230817074323181564090350274206169948974844694007353248570058668064602224532095184203352588096517497736715789989906008827319886962269839639 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G011082P08AtanDown * q11EdgeS005G011082P08AtanH0) + ((q11EdgeS005G011082P08AtanDown * q11EdgeS005G011082P08AtanP6) / (13 : Rat))) + (q11EdgeS005G011082P08AtanUp - q11EdgeS005G011082P08AtanDown)) = q11EdgeS005G011082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_fa95ea5471e40fb9 : q11EdgeS005G011082P08AtanShifted.lo = N3.frac (4321469720898653248814079245242900916528321623158513204475551203133410083151709221497949259361660441457539785109830478562083424431294459286765501351058343013401483698286097149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G011082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_672f4333cfb7ed31 : q11EdgeS005G011082P08AtanShifted.hi = N3.frac (4321469720912063754213329721152087223998059790145029188362128381655080652816854019963987100896712531134281695453868544088067943685447000277953152893043191230622495537616129283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G011082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082P08AtanShifted_exact : atanS q11EdgeS005G011082P08AtanReduced = q11EdgeS005G011082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G011082P08AtanReduced q11EdgeS005G011082P08AtanRatio q11EdgeS005G011082P08AtanIndex q11EdgeS005G011082P08AtanSeries q11EdgeS005G011082P08AtanShifted
    q11EdgeS005G011082P08AtanIndex_exact q11EdgeS005G011082P08AtanRatio_exact q11EdgeS005G011082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G011082P08AtanSeries.lo = N3.frac (1487430797463185310113026845140537961403585958201024472803652084221919913167407035579218969312844018588016841628995444389577691736431247414132586070275108675305) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9e3604d10b6ba124
  have hBridge9 : q11EdgeS005G011082P08AtanSeries.hi = N3.frac (1487430797491309178270230817074323181564090350274206169948974844694007353248570058668064602224532095184203352588096517497736715789989906008827319886962269839639) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_34681f176bf48d98
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (1487430797463185310113026845140537961403585958201024472803652084221919913167407035579218969312844018588016841628995444389577691736431247414132586070275108675305 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (4321469720898653248814079245242900916528321623158513204475551203133410083151709221497949259361660441457539785109830478562083424431294459286765501351058343013401483698286097149 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G011082P08AtanSeries.lo) = N3.frac (4321469720898653248814079245242900916528321623158513204475551203133410083151709221497949259361660441457539785109830478562083424431294459286765501351058343013401483698286097149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (1487430797491309178270230817074323181564090350274206169948974844694007353248570058668064602224532095184203352588096517497736715789989906008827319886962269839639 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (4321469720912063754213329721152087223998059790145029188362128381655080652816854019963987100896712531134281695453868544088067943685447000277953152893043191230622495537616129283 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G011082P08AtanSeries.hi) = N3.frac (4321469720912063754213329721152087223998059790145029188362128381655080652816854019963987100896712531134281695453868544088067943685447000277953152893043191230622495537616129283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G011082P08AtanShifted.lo = N3.frac (4321469720898653248814079245242900916528321623158513204475551203133410083151709221497949259361660441457539785109830478562083424431294459286765501351058343013401483698286097149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fa95ea5471e40fb9
  have hBridge21 : q11EdgeS005G011082P08AtanShifted.hi = N3.frac (4321469720912063754213329721152087223998059790145029188362128381655080652816854019963987100896712531134281695453868544088067943685447000277953152893043191230622495537616129283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_672f4333cfb7ed31
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (4321469720898653248814079245242900916528321623158513204475551203133410083151709221497949259361660441457539785109830478562083424431294459286765501351058343013401483698286097149 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (4321469720898653248814079245242900916528321623158513204475551203133410083151709221497949259361660441457539785109830478562083424431294459286765501351058343013401483698286097149 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G011082P08AtanSeries.lo) = q11EdgeS005G011082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (4321469720912063754213329721152087223998059790145029188362128381655080652816854019963987100896712531134281695453868544088067943685447000277953152893043191230622495537616129283 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (4321469720912063754213329721152087223998059790145029188362128381655080652816854019963987100896712531134281695453868544088067943685447000277953152893043191230622495537616129283 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G011082P08AtanSeries.hi) = q11EdgeS005G011082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G011082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_05c106a522137dcc : q11EdgeS005G011082P08AtanPositive.lo = N3.frac (4321469720898653248814079245242900916528321623158513204475551203133410083151709221497949259361660441457539785109830478562083424431294459286765501351058343013401483698286097149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G011082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ecbc173e3df3c63f : q11EdgeS005G011082P08AtanPositive.hi = N3.frac (4321469720912063754213329721152087223998059790145029188362128381655080652816854019963987100896712531134281695453868544088067943685447000277953152893043191230622495537616129283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G011082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082P08AtanPositive_exact : atanP q11EdgeS005G011082P08AtanMagnitude = q11EdgeS005G011082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G011082P08AtanMagnitude q11EdgeS005G011082P08AtanReduced q11EdgeS005G011082P08AtanShifted q11EdgeS005G011082P08AtanPositive
    q11EdgeS005G011082P08AtanReduced_exact q11EdgeS005G011082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G011082P08AtanMagnitude = N3.frac (256653295997786126401) (850490831612500000000) := by simp only [q11EdgeS005G011082P08AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (850490831612500000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (256653295997786126401 : Int) * 1 ≤ (1 : Int) * 850490831612500000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G011082P08AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G011082P08AtanShifted.lo = N3.frac (4321469720898653248814079245242900916528321623158513204475551203133410083151709221497949259361660441457539785109830478562083424431294459286765501351058343013401483698286097149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fa95ea5471e40fb9
  have hBridge10 : q11EdgeS005G011082P08AtanShifted.hi = N3.frac (4321469720912063754213329721152087223998059790145029188362128381655080652816854019963987100896712531134281695453868544088067943685447000277953152893043191230622495537616129283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_672f4333cfb7ed31
  have hBridge11 : q11EdgeS005G011082P08AtanPositive.lo = N3.frac (4321469720898653248814079245242900916528321623158513204475551203133410083151709221497949259361660441457539785109830478562083424431294459286765501351058343013401483698286097149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_05c106a522137dcc
  have hBridge12 : q11EdgeS005G011082P08AtanPositive.hi = N3.frac (4321469720912063754213329721152087223998059790145029188362128381655080652816854019963987100896712531134281695453868544088067943685447000277953152893043191230622495537616129283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ecbc173e3df3c63f
  have hInt13 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (4321469720898653248814079245242900916528321623158513204475551203133410083151709221497949259361660441457539785109830478562083424431294459286765501351058343013401483698286097149 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (4321469720898653248814079245242900916528321623158513204475551203133410083151709221497949259361660441457539785109830478562083424431294459286765501351058343013401483698286097149 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G011082P08AtanShifted.lo = q11EdgeS005G011082P08AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt19 : (4321469720912063754213329721152087223998059790145029188362128381655080652816854019963987100896712531134281695453868544088067943685447000277953152893043191230622495537616129283 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (4321469720912063754213329721152087223998059790145029188362128381655080652816854019963987100896712531134281695453868544088067943685447000277953152893043191230622495537616129283 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G011082P08AtanShifted.hi = q11EdgeS005G011082P08AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G011082P08AtanValue_exact : atanI q11EdgeS005G011082P08AtanArgument = q11EdgeS005G011082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G011082P08AtanArgument q11EdgeS005G011082P08AtanMagnitude q11EdgeS005G011082P08AtanPositive q11EdgeS005G011082P08AtanValue
    q11EdgeS005G011082P08AtanMagnitude_exact q11EdgeS005G011082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G011082P08AtanArgument = N3.frac (-256653295997786126401) (850490831612500000000) := by simp only [q11EdgeS005G011082P08AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (850490831612500000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-256653295997786126401 : Int) * 1 < (0 : Int) * 850490831612500000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G011082P08AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G011082P08AtanPositive.lo = N3.frac (4321469720898653248814079245242900916528321623158513204475551203133410083151709221497949259361660441457539785109830478562083424431294459286765501351058343013401483698286097149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_05c106a522137dcc
  have hBridge10 : q11EdgeS005G011082P08AtanPositive.hi = N3.frac (4321469720912063754213329721152087223998059790145029188362128381655080652816854019963987100896712531134281695453868544088067943685447000277953152893043191230622495537616129283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ecbc173e3df3c63f
  have hBridge11 : (-q11EdgeS005G011082P08AtanPositive.hi) = N3.frac (-4321469720912063754213329721152087223998059790145029188362128381655080652816854019963987100896712531134281695453868544088067943685447000277953152893043191230622495537616129283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (4321469720912063754213329721152087223998059790145029188362128381655080652816854019963987100896712531134281695453868544088067943685447000277953152893043191230622495537616129283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : (-322245512129 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (-4321469720912063754213329721152087223998059790145029188362128381655080652816854019963987100896712531134281695453868544088067943685447000277953152893043191230622495537616129283 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1938139811447918493005769415485438236641341979733677238423272204931267976638246214264951609191209230830121006405982650486279999482747528871622298909316081672393453416210235392 rfl
  have hInt14 : (-4321469720912063754213329721152087223998059790145029188362128381655080652816854019963987100896712531134281695453868544088067943685447000277953152893043191230622495537616129283 : Int) * 1099511627776 < ((-322245512129 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 12806848181820252560468643573874482144518522116667308105804213762657766709266610318206738521690826045056048062246611689374739132628193224137096053617028110327606546583789764607 rfl
  have hBridge15 : (rdn (-q11EdgeS005G011082P08AtanPositive.hi)) = N3.frac (-322245512129) 1099511627776 := root129_rdn_cert (-322245512129 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G011082P08AtanPositive.lo) = N3.frac (-4321469720898653248814079245242900916528321623158513204475551203133410083151709221497949259361660441457539785109830478562083424431294459286765501351058343013401483698286097149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (4321469720898653248814079245242900916528321623158513204475551203133410083151709221497949259361660441457539785109830478562083424431294459286765501351058343013401483698286097149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((-322245512127 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (-4321469720898653248814079245242900916528321623158513204475551203133410083151709221497949259361660441457539785109830478562083424431294459286765501351058343013401483698286097149 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1938158439008474976783466903828157699340171969505352407611139580698797902866124681211927159733997445557097541134776700735334659999105994261340815627938252283924862352937189375 rfl
  have hInt19 : (-4321469720898653248814079245242900916528321623158513204475551203133410083151709221497949259361660441457539785109830478562083424431294459286765501351058343013401483698286097149 : Int) * 1099511627776 ≤ (-322245512127 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 12806829554259696076690946085531762681819692126895632936616346386890236783038731851259762971148037830329071527517817639125684472111834758747377536898405939716075137647062810624 rfl
  have hBridge20 : (rup (-q11EdgeS005G011082P08AtanPositive.lo)) = N3.frac (-322245512127) 1099511627776 := root129_rup_cert (-322245512127 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G011082P08AtanValue.lo = N3.frac (-322245512129) (1099511627776) := by simp only [q11EdgeS005G011082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G011082P08AtanValue.hi = N3.frac (-322245512127) (1099511627776) := by simp only [q11EdgeS005G011082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-322245512129 : Int) * 1099511627776 = (-322245512129 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G011082P08AtanPositive.hi)) = q11EdgeS005G011082P08AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-322245512127 : Int) * 1099511627776 = (-322245512127 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G011082P08AtanPositive.lo)) = q11EdgeS005G011082P08AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G011082P08 : EV := ⟨⟨((-12666266199 : Rat) / 274877906944), ((-25332532313 : Rat) / 549755813888)⟩, ⟨((360970223289 : Rat) / 2199023255552), ((90242556067 : Rat) / 549755813888)⟩, ⟨((-322245512129 : Rat) / 1099511627776), ((-322245512127 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G011082P08AtU_exact : edge q11EdgeS005G011082P08U q11EdgeS005G011082Y = q11EdgeS005G011082P08 := by
  refine q11Edge082_exact q11EdgeS005G011082P08U q11EdgeS005G011082Y q11EdgeS005G011082P08LogArgument q11EdgeS005G011082P08AtanArgument q11EdgeS005G011082P08LogValue q11EdgeS005G011082P08AtanValue q11EdgeS005G011082P08
    q11EdgeS005G011082P08LogArgument_exact q11EdgeS005G011082P08AtanArgument_exact q11EdgeS005G011082P08LogValue_exact q11EdgeS005G011082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G011082P08U = N3.frac (-256653295997786126401) (753885727751597005000) := by simp only [q11EdgeS005G011082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (-256653295997786126401 : Int) * 1 < (0 : Int) * 753885727751597005000 := by decide +kernel
  have hBridge19 : q11EdgeS005G011082P08U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (150777145550319401 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 150777145550319401 ≤ (170098166322500000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G011082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G011082P08LogValue.lo = N3.frac (360970223289) (1099511627776) := by simp only [q11EdgeS005G011082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G011082P08LogValue.hi = N3.frac (90242556067) (274877906944) := by simp only [q11EdgeS005G011082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (360970223289 : Int) * (2199023255552 : Int) = (360970223289 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082P08LogValue.lo) = N3.frac (360970223289) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (90242556067 : Int) * (549755813888 : Int) = (90242556067 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082P08LogValue.hi) = N3.frac (90242556067) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G011082P08AtanValue.lo = N3.frac (-322245512129) (1099511627776) := by simp only [q11EdgeS005G011082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G011082P08AtanValue.hi = N3.frac (-322245512127) (1099511627776) := by simp only [q11EdgeS005G011082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((90242556067 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-459513257821 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082P08LogValue.hi) - (1 : Rat)) = N3.frac (-459513257821) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (753885727751597005000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (414453061838626399775558205440000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-256653295997786126401 : Int) * (-459513257821 : Int) * (414453061838626399775558205440000 : Int) = (117935592174440123746119607832221 : Int) * 753885727751597005000 * 549755813888 := by decide +kernel
  have hBridge47 : (q11EdgeS005G011082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082P08LogValue.hi) - (1 : Rat))) = N3.frac (117935592174440123746119607832221) (414453061838626399775558205440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (150777145550319401 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (5180663272982829997194477568 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (170098166322500000 : Int) * (-322245512129 : Int) * (5180663272982829997194477568 : Int) = (-1712917834962432283612578125 : Int) * 150777145550319401 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G011082Y * q11EdgeS005G011082P08AtanValue.lo) = N3.frac (-1712917834962432283612578125) (5180663272982829997194477568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (414453061838626399775558205440000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (5180663272982829997194477568 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (414453061838626399775558205440000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((117935592174440123746119607832221 : Int) * 5180663272982829997194477568 + (-1712917834962432283612578125 : Int) * 414453061838626399775558205440000) * (414453061838626399775558205440000 : Int) = (-19097834622554458942886642167779 : Int) * 414453061838626399775558205440000 * 5180663272982829997194477568 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G011082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS005G011082Y * q11EdgeS005G011082P08AtanValue.lo)) = N3.frac (-19097834622554458942886642167779) (414453061838626399775558205440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((360970223289 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1838053032263 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082P08LogValue.lo) - (1 : Rat)) = N3.frac (-1838053032263) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (753885727751597005000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (1657812247354505599102232821760000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-256653295997786126401 : Int) * (-1838053032263 : Int) * (1657812247354505599102232821760000 : Int) = (471742368949024071766311049075463 : Int) * 753885727751597005000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G011082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082P08LogValue.lo) - (1 : Rat))) = N3.frac (471742368949024071766311049075463) (1657812247354505599102232821760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (150777145550319401 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (5180663272982829997194477568 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (170098166322500000 : Int) * (-322245512127 : Int) * (5180663272982829997194477568 : Int) = (-1712917834951801148217421875 : Int) * 150777145550319401 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G011082Y * q11EdgeS005G011082P08AtanValue.hi) = N3.frac (-1712917834951801148217421875) (5180663272982829997194477568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1657812247354505599102232821760000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (5180663272982829997194477568 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1657812247354505599102232821760000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((471742368949024071766311049075463 : Int) * 5180663272982829997194477568 + (-1712917834951801148217421875 : Int) * 1657812247354505599102232821760000) * (1657812247354505599102232821760000 : Int) = (-76391338235552295663263950924537 : Int) * 1657812247354505599102232821760000 * 5180663272982829997194477568 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G011082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS005G011082Y * q11EdgeS005G011082P08AtanValue.hi)) = N3.frac (-76391338235552295663263950924537) (1657812247354505599102232821760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (414453061838626399775558205440000 : Nat) := by decide +kernel
  have hInt79 : (-50665064796 : Int) * 414453061838626399775558205440000 ≤ (-19097834622554458942886642167779 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-19097834622554458942886642167779 : Int) * 1099511627776 < ((-50665064796 : Int)+1) * 414453061838626399775558205440000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G011082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS005G011082Y * q11EdgeS005G011082P08AtanValue.lo))) = N3.frac (-50665064796) 1099511627776 := root129_rdn_cert (-50665064796 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1657812247354505599102232821760000 : Nat) := by decide +kernel
  have hInt83 : ((-50665064626 : Int)-1) * 1657812247354505599102232821760000 < (-76391338235552295663263950924537 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-76391338235552295663263950924537 : Int) * 1099511627776 ≤ (-50665064626 : Int) * 1657812247354505599102232821760000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G011082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS005G011082Y * q11EdgeS005G011082P08AtanValue.hi))) = N3.frac (-50665064626) 1099511627776 := root129_rup_cert (-50665064626 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G011082P08.g.lo = N3.frac (-12666266199) (274877906944) := by simp only [q11EdgeS005G011082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-50665064796 : Int) * 274877906944 = (-12666266199 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G011082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS005G011082Y * q11EdgeS005G011082P08AtanValue.lo))) = q11EdgeS005G011082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G011082P08.g.hi = N3.frac (-25332532313) (549755813888) := by simp only [q11EdgeS005G011082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-50665064626 : Int) * 549755813888 = (-25332532313 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G011082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS005G011082Y * q11EdgeS005G011082P08AtanValue.hi))) = q11EdgeS005G011082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G011082P08.l.lo = N3.frac (360970223289) (2199023255552) := by simp only [q11EdgeS005G011082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (360970223289 : Int) * 2199023255552 = (360970223289 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082P08LogValue.lo) = q11EdgeS005G011082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G011082P08.l.hi = N3.frac (90242556067) (549755813888) := by simp only [q11EdgeS005G011082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (90242556067 : Int) * 549755813888 = (90242556067 : Int) * 549755813888 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082P08LogValue.hi) = q11EdgeS005G011082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G011082P08.a.lo = N3.frac (-322245512129) (1099511627776) := by simp only [q11EdgeS005G011082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-322245512129 : Int) * 1099511627776 = (-322245512129 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G011082P08AtanValue.lo = q11EdgeS005G011082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G011082P08.a.hi = N3.frac (-322245512127) (1099511627776) := by simp only [q11EdgeS005G011082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-322245512127 : Int) * 1099511627776 = (-322245512127 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G011082P08AtanValue.hi = q11EdgeS005G011082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G011082P08_exact : edge (q11EdgeS005G011082X - pinnedEdge 8) q11EdgeS005G011082Y = q11EdgeS005G011082P08 := by
  rw [q11EdgeS005G011082P08U_exact]
  exact q11EdgeS005G011082P08AtU_exact

end Li2Lean.P0.Q11Data
end
