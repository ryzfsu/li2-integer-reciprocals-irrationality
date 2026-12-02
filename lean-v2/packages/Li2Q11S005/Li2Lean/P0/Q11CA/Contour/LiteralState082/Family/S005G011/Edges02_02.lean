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

def q11EdgeS005G011082P02U : Rat := ((308760999815911627349 : Rat) / 753885727751597005000)
def q11EdgeS005G011082P02LogArgument : Rat := ((818668009664243209327853956945293444767801 : Rat) / 568343690507555038615793327924970025000000)
def q11EdgeS005G011082P02AtanArgument : Rat := ((308760999815911627349 : Rat) / 850490831612500000000)
theorem q11EdgeS005G011082P02U_exact : q11EdgeS005G011082X - pinnedEdge 2 = q11EdgeS005G011082P02U := by
  have hBridge1 : q11EdgeS005G011082X = N3.frac (685703863691710129849) (753885727751597005000) := by simp only [q11EdgeS005G011082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (753885727751597005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (753885727751597005000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((685703863691710129849 : Int) * 32 - (16 : Int) * 753885727751597005000) * (753885727751597005000 : Int) = (308760999815911627349 : Int) * 753885727751597005000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G011082X - pinnedEdge 2) = N3.frac (308760999815911627349) (753885727751597005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G011082P02U = N3.frac (308760999815911627349) (753885727751597005000) := by simp only [q11EdgeS005G011082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (753885727751597005000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (753885727751597005000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (308760999815911627349 : Int) * 753885727751597005000 = (308760999815911627349 : Int) * 753885727751597005000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G011082X - pinnedEdge 2) = q11EdgeS005G011082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G011082P02LogArgument_exact : q11EdgeS005G011082P02U ^ 2 + q11EdgeS005G011082Y ^ 2 = q11EdgeS005G011082P02LogArgument := by
  have hBridge1 : q11EdgeS005G011082P02U = N3.frac (308760999815911627349) (753885727751597005000) := by simp only [q11EdgeS005G011082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (753885727751597005000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (753885727751597005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (568343690507555038615793327924970025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (308760999815911627349 : Int) * (308760999815911627349 : Int) * (568343690507555038615793327924970025000000 : Int) = (95333355007321379977697706945293444767801 : Int) * 753885727751597005000 * 753885727751597005000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G011082P02U * q11EdgeS005G011082P02U) = N3.frac (95333355007321379977697706945293444767801) (568343690507555038615793327924970025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082P02U ^ 2) = (q11EdgeS005G011082P02U * q11EdgeS005G011082P02U) := pow_two q11EdgeS005G011082P02U
  have hBridge8 : (q11EdgeS005G011082P02U ^ 2) = N3.frac (95333355007321379977697706945293444767801) (568343690507555038615793327924970025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((95333355007321379977697706945293444767801 : Int) * 22733747620302201544631733116998801 + (28933386186276873174006250000000000 : Int) * 568343690507555038615793327924970025000000) * (568343690507555038615793327924970025000000 : Int) = (818668009664243209327853956945293444767801 : Int) * 568343690507555038615793327924970025000000 * 22733747620302201544631733116998801 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G011082P02U ^ 2) + (q11EdgeS005G011082Y ^ 2)) = N3.frac (818668009664243209327853956945293444767801) (568343690507555038615793327924970025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G011082P02LogArgument = N3.frac (818668009664243209327853956945293444767801) (568343690507555038615793327924970025000000) := by simp only [q11EdgeS005G011082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (568343690507555038615793327924970025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (568343690507555038615793327924970025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (818668009664243209327853956945293444767801 : Int) * 568343690507555038615793327924970025000000 = (818668009664243209327853956945293444767801 : Int) * 568343690507555038615793327924970025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G011082P02U ^ 2) + (q11EdgeS005G011082Y ^ 2)) = q11EdgeS005G011082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G011082P02AtanArgument_exact : q11EdgeS005G011082P02U / q11EdgeS005G011082Y = q11EdgeS005G011082P02AtanArgument := by
  have hBridge1 : q11EdgeS005G011082P02U = N3.frac (308760999815911627349) (753885727751597005000) := by simp only [q11EdgeS005G011082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G011082Y = N3.frac (170098166322500000) (150777145550319401) := by simp only [q11EdgeS005G011082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (753885727751597005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (150777145550319401 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (850490831612500000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (170098166322500000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (308760999815911627349 : Int) * 150777145550319401 * (850490831612500000000 : Int) = (308760999815911627349 : Int) * 753885727751597005000 * (170098166322500000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G011082P02U / q11EdgeS005G011082Y) = N3.frac (308760999815911627349) (850490831612500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G011082P02AtanArgument = N3.frac (308760999815911627349) (850490831612500000000) := by simp only [q11EdgeS005G011082P02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (850490831612500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (850490831612500000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (308760999815911627349 : Int) * 850490831612500000000 = (308760999815911627349 : Int) * 850490831612500000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G011082P02U / q11EdgeS005G011082Y) = q11EdgeS005G011082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G011082P02LogK : Int := 1
def q11EdgeS005G011082P02LogDown : Rat := ((791893189761 : Rat) / 1099511627776)
def q11EdgeS005G011082P02LogUp : Rat := ((395946594881 : Rat) / 549755813888)
def q11EdgeS005G011082P02LogY : Rat := ((-307618438015 : Rat) / 1891404817537)
theorem q11EdgeS005G011082P02LogK_exact : logRed q11EdgeS005G011082P02LogArgument = q11EdgeS005G011082P02LogK := by
  have hBridge1 : q11EdgeS005G011082P02LogArgument = N3.frac (818668009664243209327853956945293444767801) (568343690507555038615793327924970025000000) := by simp only [q11EdgeS005G011082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (568343690507555038615793327924970025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (50588985901703575731675725456552920072201 : Int) * 818668009664243209327853956945293444767801 + (-72870668032039295936338211246132058642184 : Int) * 568343690507555038615793327924970025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G011082P02LogArgument.num = (818668009664243209327853956945293444767801 : Int) ∧ q11EdgeS005G011082P02LogArgument.den = (568343690507555038615793327924970025000000 : Nat) := N3.canonical hInt2 (50588985901703575731675725456552920072201) (-72870668032039295936338211246132058642184) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 139 ≤ 818668009664243209327853956945293444767801 := by decide +kernel
  have hInt6 : (818668009664243209327853956945293444767801 : Nat) < 2 ^ (139 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 818668009664243209327853956945293444767801 = 139 := N3.log2 hInt5 hInt6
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
  have hInt21 : (818668009664243209327853956945293444767801 : Int) * 1 * (1136687381015110077231586655849940050000000 : Int) = (818668009664243209327853956945293444767801 : Int) * 568343690507555038615793327924970025000000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G011082P02LogArgument / pow2z (1 : Int)) = N3.frac (818668009664243209327853956945293444767801) (1136687381015110077231586655849940050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (818668009664243209327853956945293444767801 : Int) * 3 ≤ (4 : Int) * 1136687381015110077231586655849940050000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G011082P02LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (1136687381015110077231586655849940050000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 1136687381015110077231586655849940050000000 ≤ (818668009664243209327853956945293444767801 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G011082P02LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (139 : Int) - 138 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G011082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G011082P02LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 818668009664243209327853956945293444767801 : Int) - (Nat.log2 568343690507555038615793327924970025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G011082P02LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS005G011082P02LogDown_exact : rdn (q11EdgeS005G011082P02LogArgument / pow2z q11EdgeS005G011082P02LogK) = q11EdgeS005G011082P02LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G011082P02LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G011082P02LogK]
  have hBridge8 : pow2z q11EdgeS005G011082P02LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082P02LogArgument = N3.frac (818668009664243209327853956945293444767801) (568343690507555038615793327924970025000000) := by simp only [q11EdgeS005G011082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (568343690507555038615793327924970025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1136687381015110077231586655849940050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (818668009664243209327853956945293444767801 : Int) * 1 * (1136687381015110077231586655849940050000000 : Int) = (818668009664243209327853956945293444767801 : Int) * 568343690507555038615793327924970025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G011082P02LogArgument / pow2z q11EdgeS005G011082P02LogK) = N3.frac (818668009664243209327853956945293444767801) (1136687381015110077231586655849940050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1136687381015110077231586655849940050000000 : Nat) := by decide +kernel
  have hInt17 : (791893189761 : Int) * 1136687381015110077231586655849940050000000 ≤ (818668009664243209327853956945293444767801 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (818668009664243209327853956945293444767801 : Int) * 1099511627776 < ((791893189761 : Int)+1) * 1136687381015110077231586655849940050000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G011082P02LogArgument / pow2z q11EdgeS005G011082P02LogK)) = N3.frac (791893189761) 1099511627776 := root129_rdn_cert (791893189761 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G011082P02LogDown = N3.frac (791893189761) (1099511627776) := by simp only [q11EdgeS005G011082P02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (791893189761 : Int) * 1099511627776 = (791893189761 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G011082P02LogArgument / pow2z q11EdgeS005G011082P02LogK)) = q11EdgeS005G011082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G011082P02LogUp_exact : rup (q11EdgeS005G011082P02LogArgument / pow2z q11EdgeS005G011082P02LogK) = q11EdgeS005G011082P02LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G011082P02LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G011082P02LogK]
  have hBridge8 : pow2z q11EdgeS005G011082P02LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082P02LogArgument = N3.frac (818668009664243209327853956945293444767801) (568343690507555038615793327924970025000000) := by simp only [q11EdgeS005G011082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (568343690507555038615793327924970025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1136687381015110077231586655849940050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (818668009664243209327853956945293444767801 : Int) * 1 * (1136687381015110077231586655849940050000000 : Int) = (818668009664243209327853956945293444767801 : Int) * 568343690507555038615793327924970025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G011082P02LogArgument / pow2z q11EdgeS005G011082P02LogK) = N3.frac (818668009664243209327853956945293444767801) (1136687381015110077231586655849940050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1136687381015110077231586655849940050000000 : Nat) := by decide +kernel
  have hInt17 : ((791893189762 : Int)-1) * 1136687381015110077231586655849940050000000 < (818668009664243209327853956945293444767801 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (818668009664243209327853956945293444767801 : Int) * 1099511627776 ≤ (791893189762 : Int) * 1136687381015110077231586655849940050000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G011082P02LogArgument / pow2z q11EdgeS005G011082P02LogK)) = N3.frac (791893189762) 1099511627776 := root129_rup_cert (791893189762 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G011082P02LogUp = N3.frac (395946594881) (549755813888) := by simp only [q11EdgeS005G011082P02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (791893189762 : Int) * 549755813888 = (395946594881 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G011082P02LogArgument / pow2z q11EdgeS005G011082P02LogK)) = q11EdgeS005G011082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G011082P02LogY_exact : logCoordinate q11EdgeS005G011082P02LogDown = q11EdgeS005G011082P02LogY := by
  have hBridge1 : q11EdgeS005G011082P02LogDown = N3.frac (791893189761) (1099511627776) := by simp only [q11EdgeS005G011082P02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((791893189761 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-307618438015 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G011082P02LogDown - (1 : Rat)) = N3.frac (-307618438015) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((791893189761 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1891404817537 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G011082P02LogDown + (1 : Rat)) = N3.frac (1891404817537) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1891404817537 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1891404817537 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-307618438015 : Int) * 1099511627776 * (1891404817537 : Int) = (-307618438015 : Int) * 1099511627776 * (1891404817537 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G011082P02LogDown - (1 : Rat)) / (q11EdgeS005G011082P02LogDown + (1 : Rat))) = N3.frac (-307618438015) (1891404817537) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G011082P02LogDown = ((q11EdgeS005G011082P02LogDown - (1 : Rat)) / (q11EdgeS005G011082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G011082P02LogDown = N3.frac (-307618438015) (1891404817537) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G011082P02LogY = N3.frac (-307618438015) (1891404817537) := by simp only [q11EdgeS005G011082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1891404817537 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1891404817537 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-307618438015 : Int) * 1891404817537 = (-307618438015 : Int) * 1891404817537 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G011082P02LogDown = q11EdgeS005G011082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G011082P02LogH0 : Rat := ((58526697201576475649986229489204116118691675891736812670599932322522805155456502169089460706356100386814938353643310744237476 : Rat) / 58006959681675439061341989710065850775551376648739617528154257313568290658902164862752966137828688989835371963886649826142051)
def q11EdgeS005G011082P02LogH1 : Rat := ((5492364412106986504281083028689680783647543598479387267843557849528087279181718293493660966946850113 : Rat) / 16214782278743190177944010063579818027241536164113547337874164028201507921129290661412452116067118179)
def q11EdgeS005G011082P02LogH2 : Rat := ((4619983848065498417160016303488533536723845243462900160599290291685178803616 : Rat) / 22662725799616515940914476111036011166669793822588190294977663604615597897455)
def q11EdgeS005G011082P02LogH3 : Rat := ((1293620662058304039316481059368826892622881467584239 : Rat) / 8868929407441645408623294849474251778175162920123573)
def q11EdgeS005G011082P02LogH4 : Rat := ((40203195952484990464472084 : Rat) / 354163806196415054011890531)
def q11EdgeS005G011082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G011082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G011082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G011082P02LogP1 : Rat := ((94629103406788397140225 : Rat) / 3577412183802172262746369)
def q11EdgeS005G011082P02LogP2 : Rat := ((8954667211572651429851313984263414958313050625 : Rat) / 12797877932816227140870555338346683662590422684161)
def q11EdgeS005G011082P02LogP3 : Rat := ((847372129537285946058264199633952083975044673918664425453045648890625 : Rat) / 45783284443669729173564598204113153872060189540582202616116492130536561409)
def q11EdgeS005G011082P02LogP4 : Rat := ((80186064870014324485771585540409498209142604286539451420793927783787946198570498193812890625 : Rat) / 163785679583264547251959697611917353810520567314278255938122868971732403243730208701135879960273921)
def q11EdgeS005G011082P02LogP5 : Rat := ((7587935424368027924694732773579352309360150125194595890565538740830760216964675871864035397127948579507490712890625 : Rat) / 585928885673489283447898885960261118944963400492319368971255124379477683423254190532858243816451403937731029938248988142849)
def q11EdgeS005G011082P02LogP6 : Rat := ((718039525916554913275017173608329983403757091690530552258989120447919450717948727323662662554486585589988998060216167009977465293212890625 : Rat) / 2096109134449970622755615168793762512270671722920337984050609388852460031057250362336188439760610357975702369967076093208405839151108320485628065281)
theorem q11EdgeS005G011082P02LogH6_exact : hsum (q11EdgeS005G011082P02LogY ^ 2) 6 0 = q11EdgeS005G011082P02LogH6 := by
  have hBridge1 : q11EdgeS005G011082P02LogY = N3.frac (-307618438015) (1891404817537) := by simp only [q11EdgeS005G011082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1891404817537 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1891404817537 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3577412183802172262746369 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-307618438015 : Int) * (-307618438015 : Int) * (3577412183802172262746369 : Int) = (94629103406788397140225 : Int) * 1891404817537 * 1891404817537 := by decide +kernel
  have hBridge6 : (q11EdgeS005G011082P02LogY * q11EdgeS005G011082P02LogY) = N3.frac (94629103406788397140225) (3577412183802172262746369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082P02LogY ^ 2) = (q11EdgeS005G011082P02LogY * q11EdgeS005G011082P02LogY) := pow_two q11EdgeS005G011082P02LogY
  have hBridge8 : (q11EdgeS005G011082P02LogY ^ 2) = N3.frac (94629103406788397140225) (3577412183802172262746369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082P02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G011082P02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G011082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G011082P02LogH5_exact : hsum (q11EdgeS005G011082P02LogY ^ 2) 5 1 = q11EdgeS005G011082P02LogH5 := by
  have hBridge1 : q11EdgeS005G011082P02LogY = N3.frac (-307618438015) (1891404817537) := by simp only [q11EdgeS005G011082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1891404817537 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1891404817537 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3577412183802172262746369 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-307618438015 : Int) * (-307618438015 : Int) * (3577412183802172262746369 : Int) = (94629103406788397140225 : Int) * 1891404817537 * 1891404817537 := by decide +kernel
  have hBridge6 : (q11EdgeS005G011082P02LogY * q11EdgeS005G011082P02LogY) = N3.frac (94629103406788397140225) (3577412183802172262746369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082P02LogY ^ 2) = (q11EdgeS005G011082P02LogY * q11EdgeS005G011082P02LogY) := pow_two q11EdgeS005G011082P02LogY
  have hBridge8 : (q11EdgeS005G011082P02LogY ^ 2) = N3.frac (94629103406788397140225) (3577412183802172262746369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082P02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G011082P02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G011082P02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G011082P02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3577412183802172262746369 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (94629103406788397140225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3577412183802172262746369 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G011082P02LogY ^ 2) * q11EdgeS005G011082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G011082P02LogY ^ 2) * q11EdgeS005G011082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G011082P02LogY ^ 2) * q11EdgeS005G011082P02LogH6)) = q11EdgeS005G011082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G011082P02LogY ^ 2) 5 0 q11EdgeS005G011082P02LogH6 q11EdgeS005G011082P02LogH5 q11EdgeS005G011082P02LogH6_exact hBridge32
theorem q11EdgeS005G011082P02LogH4_exact : hsum (q11EdgeS005G011082P02LogY ^ 2) 4 2 = q11EdgeS005G011082P02LogH4 := by
  have hBridge1 : q11EdgeS005G011082P02LogY = N3.frac (-307618438015) (1891404817537) := by simp only [q11EdgeS005G011082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1891404817537 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1891404817537 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3577412183802172262746369 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-307618438015 : Int) * (-307618438015 : Int) * (3577412183802172262746369 : Int) = (94629103406788397140225 : Int) * 1891404817537 * 1891404817537 := by decide +kernel
  have hBridge6 : (q11EdgeS005G011082P02LogY * q11EdgeS005G011082P02LogY) = N3.frac (94629103406788397140225) (3577412183802172262746369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082P02LogY ^ 2) = (q11EdgeS005G011082P02LogY * q11EdgeS005G011082P02LogY) := pow_two q11EdgeS005G011082P02LogY
  have hBridge8 : (q11EdgeS005G011082P02LogY ^ 2) = N3.frac (94629103406788397140225) (3577412183802172262746369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082P02LogH4 = N3.frac (40203195952484990464472084) (354163806196415054011890531) := by simp only [q11EdgeS005G011082P02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G011082P02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G011082P02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3577412183802172262746369 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (39351534021823894890210059 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (94629103406788397140225 : Int) * (1 : Int) * (39351534021823894890210059 : Int) = (94629103406788397140225 : Int) * 3577412183802172262746369 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G011082P02LogY ^ 2) * q11EdgeS005G011082P02LogH5) = N3.frac (94629103406788397140225) (39351534021823894890210059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (39351534021823894890210059 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (354163806196415054011890531 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 39351534021823894890210059 + (94629103406788397140225 : Int) * 9) * (354163806196415054011890531 : Int) = (40203195952484990464472084 : Int) * 9 * 39351534021823894890210059 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G011082P02LogY ^ 2) * q11EdgeS005G011082P02LogH5)) = N3.frac (40203195952484990464472084) (354163806196415054011890531) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (354163806196415054011890531 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (354163806196415054011890531 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (40203195952484990464472084 : Int) * 354163806196415054011890531 = (40203195952484990464472084 : Int) * 354163806196415054011890531 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G011082P02LogY ^ 2) * q11EdgeS005G011082P02LogH5)) = q11EdgeS005G011082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G011082P02LogY ^ 2) 4 1 q11EdgeS005G011082P02LogH5 q11EdgeS005G011082P02LogH4 q11EdgeS005G011082P02LogH5_exact hBridge32
theorem q11EdgeS005G011082P02LogH3_exact : hsum (q11EdgeS005G011082P02LogY ^ 2) 3 3 = q11EdgeS005G011082P02LogH3 := by
  have hBridge1 : q11EdgeS005G011082P02LogY = N3.frac (-307618438015) (1891404817537) := by simp only [q11EdgeS005G011082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1891404817537 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1891404817537 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3577412183802172262746369 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-307618438015 : Int) * (-307618438015 : Int) * (3577412183802172262746369 : Int) = (94629103406788397140225 : Int) * 1891404817537 * 1891404817537 := by decide +kernel
  have hBridge6 : (q11EdgeS005G011082P02LogY * q11EdgeS005G011082P02LogY) = N3.frac (94629103406788397140225) (3577412183802172262746369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082P02LogY ^ 2) = (q11EdgeS005G011082P02LogY * q11EdgeS005G011082P02LogY) := pow_two q11EdgeS005G011082P02LogY
  have hBridge8 : (q11EdgeS005G011082P02LogY ^ 2) = N3.frac (94629103406788397140225) (3577412183802172262746369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082P02LogH3 = N3.frac (1293620662058304039316481059368826892622881467584239) (8868929407441645408623294849474251778175162920123573) := by simp only [q11EdgeS005G011082P02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G011082P02LogH4 = N3.frac (40203195952484990464472084) (354163806196415054011890531) := by simp only [q11EdgeS005G011082P02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3577412183802172262746369 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (354163806196415054011890531 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1266989915348806486946184978496321682596451845731939 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (94629103406788397140225 : Int) * (40203195952484990464472084 : Int) * (1266989915348806486946184978496321682596451845731939 : Int) = (3804392387071078910042297267500744289489945978900 : Int) * 3577412183802172262746369 * 354163806196415054011890531 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G011082P02LogY ^ 2) * q11EdgeS005G011082P02LogH4) = N3.frac (3804392387071078910042297267500744289489945978900) (1266989915348806486946184978496321682596451845731939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1266989915348806486946184978496321682596451845731939 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (8868929407441645408623294849474251778175162920123573 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1266989915348806486946184978496321682596451845731939 + (3804392387071078910042297267500744289489945978900 : Int) * 7) * (8868929407441645408623294849474251778175162920123573 : Int) = (1293620662058304039316481059368826892622881467584239 : Int) * 7 * 1266989915348806486946184978496321682596451845731939 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G011082P02LogY ^ 2) * q11EdgeS005G011082P02LogH4)) = N3.frac (1293620662058304039316481059368826892622881467584239) (8868929407441645408623294849474251778175162920123573) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8868929407441645408623294849474251778175162920123573 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8868929407441645408623294849474251778175162920123573 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1293620662058304039316481059368826892622881467584239 : Int) * 8868929407441645408623294849474251778175162920123573 = (1293620662058304039316481059368826892622881467584239 : Int) * 8868929407441645408623294849474251778175162920123573 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G011082P02LogY ^ 2) * q11EdgeS005G011082P02LogH4)) = q11EdgeS005G011082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G011082P02LogY ^ 2) 3 2 q11EdgeS005G011082P02LogH4 q11EdgeS005G011082P02LogH3 q11EdgeS005G011082P02LogH4_exact hBridge32
theorem q11EdgeS005G011082P02LogH2_exact : hsum (q11EdgeS005G011082P02LogY ^ 2) 2 4 = q11EdgeS005G011082P02LogH2 := by
  have hBridge1 : q11EdgeS005G011082P02LogY = N3.frac (-307618438015) (1891404817537) := by simp only [q11EdgeS005G011082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1891404817537 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1891404817537 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3577412183802172262746369 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-307618438015 : Int) * (-307618438015 : Int) * (3577412183802172262746369 : Int) = (94629103406788397140225 : Int) * 1891404817537 * 1891404817537 := by decide +kernel
  have hBridge6 : (q11EdgeS005G011082P02LogY * q11EdgeS005G011082P02LogY) = N3.frac (94629103406788397140225) (3577412183802172262746369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082P02LogY ^ 2) = (q11EdgeS005G011082P02LogY * q11EdgeS005G011082P02LogY) := pow_two q11EdgeS005G011082P02LogY
  have hBridge8 : (q11EdgeS005G011082P02LogY ^ 2) = N3.frac (94629103406788397140225) (3577412183802172262746369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082P02LogH2 = N3.frac (4619983848065498417160016303488533536723845243462900160599290291685178803616) (22662725799616515940914476111036011166669793822588190294977663604615597897455) := by simp only [q11EdgeS005G011082P02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G011082P02LogH3 = N3.frac (1293620662058304039316481059368826892622881467584239) (8868929407441645408623294849474251778175162920123573) := by simp only [q11EdgeS005G011082P02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3577412183802172262746369 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (8868929407441645408623294849474251778175162920123573 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4532545159923303188182895222207202233333958764517638058995532720923119579491 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (94629103406788397140225 : Int) * (1293620662058304039316481059368826892622881467584239 : Int) * (4532545159923303188182895222207202233333958764517638058995532720923119579491 : Int) = (17487737628439045795424216256266260677977295789052420320751514152411844825 : Int) * 3577412183802172262746369 * 8868929407441645408623294849474251778175162920123573 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G011082P02LogY ^ 2) * q11EdgeS005G011082P02LogH3) = N3.frac (17487737628439045795424216256266260677977295789052420320751514152411844825) (4532545159923303188182895222207202233333958764517638058995532720923119579491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4532545159923303188182895222207202233333958764517638058995532720923119579491 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (22662725799616515940914476111036011166669793822588190294977663604615597897455 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 4532545159923303188182895222207202233333958764517638058995532720923119579491 + (17487737628439045795424216256266260677977295789052420320751514152411844825 : Int) * 5) * (22662725799616515940914476111036011166669793822588190294977663604615597897455 : Int) = (4619983848065498417160016303488533536723845243462900160599290291685178803616 : Int) * 5 * 4532545159923303188182895222207202233333958764517638058995532720923119579491 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G011082P02LogY ^ 2) * q11EdgeS005G011082P02LogH3)) = N3.frac (4619983848065498417160016303488533536723845243462900160599290291685178803616) (22662725799616515940914476111036011166669793822588190294977663604615597897455) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22662725799616515940914476111036011166669793822588190294977663604615597897455 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (22662725799616515940914476111036011166669793822588190294977663604615597897455 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (4619983848065498417160016303488533536723845243462900160599290291685178803616 : Int) * 22662725799616515940914476111036011166669793822588190294977663604615597897455 = (4619983848065498417160016303488533536723845243462900160599290291685178803616 : Int) * 22662725799616515940914476111036011166669793822588190294977663604615597897455 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G011082P02LogY ^ 2) * q11EdgeS005G011082P02LogH3)) = q11EdgeS005G011082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G011082P02LogY ^ 2) 2 3 q11EdgeS005G011082P02LogH3 q11EdgeS005G011082P02LogH2 q11EdgeS005G011082P02LogH3_exact hBridge32
theorem q11EdgeS005G011082P02LogH1_exact : hsum (q11EdgeS005G011082P02LogY ^ 2) 1 5 = q11EdgeS005G011082P02LogH1 := by
  have hBridge1 : q11EdgeS005G011082P02LogY = N3.frac (-307618438015) (1891404817537) := by simp only [q11EdgeS005G011082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1891404817537 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1891404817537 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3577412183802172262746369 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-307618438015 : Int) * (-307618438015 : Int) * (3577412183802172262746369 : Int) = (94629103406788397140225 : Int) * 1891404817537 * 1891404817537 := by decide +kernel
  have hBridge6 : (q11EdgeS005G011082P02LogY * q11EdgeS005G011082P02LogY) = N3.frac (94629103406788397140225) (3577412183802172262746369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082P02LogY ^ 2) = (q11EdgeS005G011082P02LogY * q11EdgeS005G011082P02LogY) := pow_two q11EdgeS005G011082P02LogY
  have hBridge8 : (q11EdgeS005G011082P02LogY ^ 2) = N3.frac (94629103406788397140225) (3577412183802172262746369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082P02LogH1 = N3.frac (5492364412106986504281083028689680783647543598479387267843557849528087279181718293493660966946850113) (16214782278743190177944010063579818027241536164113547337874164028201507921129290661412452116067118179) := by simp only [q11EdgeS005G011082P02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G011082P02LogH2 = N3.frac (4619983848065498417160016303488533536723845243462900160599290291685178803616) (22662725799616515940914476111036011166669793822588190294977663604615597897455) := by simp only [q11EdgeS005G011082P02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3577412183802172262746369 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (22662725799616515940914476111036011166669793822588190294977663604615597897455 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (16214782278743190177944010063579818027241536164113547337874164028201507921129290661412452116067118179 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (94629103406788397140225 : Int) * (4619983848065498417160016303488533536723845243462900160599290291685178803616 : Int) * (16214782278743190177944010063579818027241536164113547337874164028201507921129290661412452116067118179 : Int) = (87436985859256444966413007496408107900364877108204821885503173460917972138621406356176928257810720 : Int) * 3577412183802172262746369 * 22662725799616515940914476111036011166669793822588190294977663604615597897455 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G011082P02LogY ^ 2) * q11EdgeS005G011082P02LogH2) = N3.frac (87436985859256444966413007496408107900364877108204821885503173460917972138621406356176928257810720) (16214782278743190177944010063579818027241536164113547337874164028201507921129290661412452116067118179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (16214782278743190177944010063579818027241536164113547337874164028201507921129290661412452116067118179 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (16214782278743190177944010063579818027241536164113547337874164028201507921129290661412452116067118179 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 16214782278743190177944010063579818027241536164113547337874164028201507921129290661412452116067118179 + (87436985859256444966413007496408107900364877108204821885503173460917972138621406356176928257810720 : Int) * 3) * (16214782278743190177944010063579818027241536164113547337874164028201507921129290661412452116067118179 : Int) = (5492364412106986504281083028689680783647543598479387267843557849528087279181718293493660966946850113 : Int) * 3 * 16214782278743190177944010063579818027241536164113547337874164028201507921129290661412452116067118179 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G011082P02LogY ^ 2) * q11EdgeS005G011082P02LogH2)) = N3.frac (5492364412106986504281083028689680783647543598479387267843557849528087279181718293493660966946850113) (16214782278743190177944010063579818027241536164113547337874164028201507921129290661412452116067118179) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16214782278743190177944010063579818027241536164113547337874164028201507921129290661412452116067118179 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (16214782278743190177944010063579818027241536164113547337874164028201507921129290661412452116067118179 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (5492364412106986504281083028689680783647543598479387267843557849528087279181718293493660966946850113 : Int) * 16214782278743190177944010063579818027241536164113547337874164028201507921129290661412452116067118179 = (5492364412106986504281083028689680783647543598479387267843557849528087279181718293493660966946850113 : Int) * 16214782278743190177944010063579818027241536164113547337874164028201507921129290661412452116067118179 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G011082P02LogY ^ 2) * q11EdgeS005G011082P02LogH2)) = q11EdgeS005G011082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G011082P02LogY ^ 2) 1 4 q11EdgeS005G011082P02LogH2 q11EdgeS005G011082P02LogH1 q11EdgeS005G011082P02LogH2_exact hBridge32
theorem q11EdgeS005G011082P02LogH0_exact : hsum (q11EdgeS005G011082P02LogY ^ 2) 0 6 = q11EdgeS005G011082P02LogH0 := by
  have hBridge1 : q11EdgeS005G011082P02LogY = N3.frac (-307618438015) (1891404817537) := by simp only [q11EdgeS005G011082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1891404817537 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1891404817537 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3577412183802172262746369 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-307618438015 : Int) * (-307618438015 : Int) * (3577412183802172262746369 : Int) = (94629103406788397140225 : Int) * 1891404817537 * 1891404817537 := by decide +kernel
  have hBridge6 : (q11EdgeS005G011082P02LogY * q11EdgeS005G011082P02LogY) = N3.frac (94629103406788397140225) (3577412183802172262746369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082P02LogY ^ 2) = (q11EdgeS005G011082P02LogY * q11EdgeS005G011082P02LogY) := pow_two q11EdgeS005G011082P02LogY
  have hBridge8 : (q11EdgeS005G011082P02LogY ^ 2) = N3.frac (94629103406788397140225) (3577412183802172262746369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082P02LogH0 = N3.frac (58526697201576475649986229489204116118691675891736812670599932322522805155456502169089460706356100386814938353643310744237476) (58006959681675439061341989710065850775551376648739617528154257313568290658902164862752966137828688989835371963886649826142051) := by simp only [q11EdgeS005G011082P02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G011082P02LogH1 = N3.frac (5492364412106986504281083028689680783647543598479387267843557849528087279181718293493660966946850113) (16214782278743190177944010063579818027241536164113547337874164028201507921129290661412452116067118179) := by simp only [q11EdgeS005G011082P02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3577412183802172262746369 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (16214782278743190177944010063579818027241536164113547337874164028201507921129290661412452116067118179 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (58006959681675439061341989710065850775551376648739617528154257313568290658902164862752966137828688989835371963886649826142051 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (94629103406788397140225 : Int) * (5492364412106986504281083028689680783647543598479387267843557849528087279181718293493660966946850113 : Int) * (58006959681675439061341989710065850775551376648739617528154257313568290658902164862752966137828688989835371963886649826142051 : Int) = (519737519901036588644239779138265343140299242997195142445675008954514496554337306336494568527411396979566389756660918095425 : Int) * 3577412183802172262746369 * 16214782278743190177944010063579818027241536164113547337874164028201507921129290661412452116067118179 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G011082P02LogY ^ 2) * q11EdgeS005G011082P02LogH1) = N3.frac (519737519901036588644239779138265343140299242997195142445675008954514496554337306336494568527411396979566389756660918095425) (58006959681675439061341989710065850775551376648739617528154257313568290658902164862752966137828688989835371963886649826142051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (58006959681675439061341989710065850775551376648739617528154257313568290658902164862752966137828688989835371963886649826142051 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (58006959681675439061341989710065850775551376648739617528154257313568290658902164862752966137828688989835371963886649826142051 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 58006959681675439061341989710065850775551376648739617528154257313568290658902164862752966137828688989835371963886649826142051 + (519737519901036588644239779138265343140299242997195142445675008954514496554337306336494568527411396979566389756660918095425 : Int) * 1) * (58006959681675439061341989710065850775551376648739617528154257313568290658902164862752966137828688989835371963886649826142051 : Int) = (58526697201576475649986229489204116118691675891736812670599932322522805155456502169089460706356100386814938353643310744237476 : Int) * 1 * 58006959681675439061341989710065850775551376648739617528154257313568290658902164862752966137828688989835371963886649826142051 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G011082P02LogY ^ 2) * q11EdgeS005G011082P02LogH1)) = N3.frac (58526697201576475649986229489204116118691675891736812670599932322522805155456502169089460706356100386814938353643310744237476) (58006959681675439061341989710065850775551376648739617528154257313568290658902164862752966137828688989835371963886649826142051) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (58006959681675439061341989710065850775551376648739617528154257313568290658902164862752966137828688989835371963886649826142051 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (58006959681675439061341989710065850775551376648739617528154257313568290658902164862752966137828688989835371963886649826142051 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (58526697201576475649986229489204116118691675891736812670599932322522805155456502169089460706356100386814938353643310744237476 : Int) * 58006959681675439061341989710065850775551376648739617528154257313568290658902164862752966137828688989835371963886649826142051 = (58526697201576475649986229489204116118691675891736812670599932322522805155456502169089460706356100386814938353643310744237476 : Int) * 58006959681675439061341989710065850775551376648739617528154257313568290658902164862752966137828688989835371963886649826142051 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G011082P02LogY ^ 2) * q11EdgeS005G011082P02LogH1)) = q11EdgeS005G011082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G011082P02LogY ^ 2) 0 5 q11EdgeS005G011082P02LogH1 q11EdgeS005G011082P02LogH0 q11EdgeS005G011082P02LogH1_exact hBridge32
theorem q11EdgeS005G011082P02LogP0_exact : (q11EdgeS005G011082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G011082P02LogP0 := by
  have hBridge1 : q11EdgeS005G011082P02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G011082P02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G011082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G011082P02LogP1_exact : (q11EdgeS005G011082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G011082P02LogP1 := by
  have hBridge1 : q11EdgeS005G011082P02LogP1 = N3.frac (94629103406788397140225) (3577412183802172262746369) := by simp only [q11EdgeS005G011082P02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G011082P02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G011082P02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G011082P02LogY = N3.frac (-307618438015) (1891404817537) := by simp only [q11EdgeS005G011082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1891404817537 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1891404817537 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3577412183802172262746369 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-307618438015 : Int) * (-307618438015 : Int) * (3577412183802172262746369 : Int) = (94629103406788397140225 : Int) * 1891404817537 * 1891404817537 := by decide +kernel
  have hBridge8 : (q11EdgeS005G011082P02LogY * q11EdgeS005G011082P02LogY) = N3.frac (94629103406788397140225) (3577412183802172262746369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082P02LogY ^ 2) = (q11EdgeS005G011082P02LogY * q11EdgeS005G011082P02LogY) := pow_two q11EdgeS005G011082P02LogY
  have hBridge10 : (q11EdgeS005G011082P02LogY ^ 2) = N3.frac (94629103406788397140225) (3577412183802172262746369) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3577412183802172262746369 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3577412183802172262746369 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (94629103406788397140225 : Int) * (3577412183802172262746369 : Int) = (94629103406788397140225 : Int) * 1 * 3577412183802172262746369 := by decide +kernel
  have hBridge15 : (q11EdgeS005G011082P02LogP0 * (q11EdgeS005G011082P02LogY ^ 2)) = N3.frac (94629103406788397140225) (3577412183802172262746369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3577412183802172262746369 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3577412183802172262746369 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (94629103406788397140225 : Int) * 3577412183802172262746369 = (94629103406788397140225 : Int) * 3577412183802172262746369 := by decide +kernel
  have hBridge19 : (q11EdgeS005G011082P02LogP0 * (q11EdgeS005G011082P02LogY ^ 2)) = q11EdgeS005G011082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082P02LogY ^ 2) 0 q11EdgeS005G011082P02LogP0 q11EdgeS005G011082P02LogP1 q11EdgeS005G011082P02LogP0_exact hBridge19
theorem q11EdgeS005G011082P02LogP2_exact : (q11EdgeS005G011082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G011082P02LogP2 := by
  have hBridge1 : q11EdgeS005G011082P02LogP2 = N3.frac (8954667211572651429851313984263414958313050625) (12797877932816227140870555338346683662590422684161) := by simp only [q11EdgeS005G011082P02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G011082P02LogP1 = N3.frac (94629103406788397140225) (3577412183802172262746369) := by simp only [q11EdgeS005G011082P02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G011082P02LogY = N3.frac (-307618438015) (1891404817537) := by simp only [q11EdgeS005G011082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1891404817537 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1891404817537 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3577412183802172262746369 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-307618438015 : Int) * (-307618438015 : Int) * (3577412183802172262746369 : Int) = (94629103406788397140225 : Int) * 1891404817537 * 1891404817537 := by decide +kernel
  have hBridge8 : (q11EdgeS005G011082P02LogY * q11EdgeS005G011082P02LogY) = N3.frac (94629103406788397140225) (3577412183802172262746369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082P02LogY ^ 2) = (q11EdgeS005G011082P02LogY * q11EdgeS005G011082P02LogY) := pow_two q11EdgeS005G011082P02LogY
  have hBridge10 : (q11EdgeS005G011082P02LogY ^ 2) = N3.frac (94629103406788397140225) (3577412183802172262746369) := hBridge9.trans hBridge8
  have hInt11 : (3577412183802172262746369 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3577412183802172262746369 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (12797877932816227140870555338346683662590422684161 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (94629103406788397140225 : Int) * (94629103406788397140225 : Int) * (12797877932816227140870555338346683662590422684161 : Int) = (8954667211572651429851313984263414958313050625 : Int) * 3577412183802172262746369 * 3577412183802172262746369 := by decide +kernel
  have hBridge15 : (q11EdgeS005G011082P02LogP1 * (q11EdgeS005G011082P02LogY ^ 2)) = N3.frac (8954667211572651429851313984263414958313050625) (12797877932816227140870555338346683662590422684161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12797877932816227140870555338346683662590422684161 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (12797877932816227140870555338346683662590422684161 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8954667211572651429851313984263414958313050625 : Int) * 12797877932816227140870555338346683662590422684161 = (8954667211572651429851313984263414958313050625 : Int) * 12797877932816227140870555338346683662590422684161 := by decide +kernel
  have hBridge19 : (q11EdgeS005G011082P02LogP1 * (q11EdgeS005G011082P02LogY ^ 2)) = q11EdgeS005G011082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082P02LogY ^ 2) 1 q11EdgeS005G011082P02LogP1 q11EdgeS005G011082P02LogP2 q11EdgeS005G011082P02LogP1_exact hBridge19
theorem q11EdgeS005G011082P02LogP3_exact : (q11EdgeS005G011082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G011082P02LogP3 := by
  have hBridge1 : q11EdgeS005G011082P02LogP3 = N3.frac (847372129537285946058264199633952083975044673918664425453045648890625) (45783284443669729173564598204113153872060189540582202616116492130536561409) := by simp only [q11EdgeS005G011082P02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G011082P02LogP2 = N3.frac (8954667211572651429851313984263414958313050625) (12797877932816227140870555338346683662590422684161) := by simp only [q11EdgeS005G011082P02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G011082P02LogY = N3.frac (-307618438015) (1891404817537) := by simp only [q11EdgeS005G011082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1891404817537 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1891404817537 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3577412183802172262746369 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-307618438015 : Int) * (-307618438015 : Int) * (3577412183802172262746369 : Int) = (94629103406788397140225 : Int) * 1891404817537 * 1891404817537 := by decide +kernel
  have hBridge8 : (q11EdgeS005G011082P02LogY * q11EdgeS005G011082P02LogY) = N3.frac (94629103406788397140225) (3577412183802172262746369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082P02LogY ^ 2) = (q11EdgeS005G011082P02LogY * q11EdgeS005G011082P02LogY) := pow_two q11EdgeS005G011082P02LogY
  have hBridge10 : (q11EdgeS005G011082P02LogY ^ 2) = N3.frac (94629103406788397140225) (3577412183802172262746369) := hBridge9.trans hBridge8
  have hInt11 : (12797877932816227140870555338346683662590422684161 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3577412183802172262746369 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (45783284443669729173564598204113153872060189540582202616116492130536561409 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (8954667211572651429851313984263414958313050625 : Int) * (94629103406788397140225 : Int) * (45783284443669729173564598204113153872060189540582202616116492130536561409 : Int) = (847372129537285946058264199633952083975044673918664425453045648890625 : Int) * 12797877932816227140870555338346683662590422684161 * 3577412183802172262746369 := by decide +kernel
  have hBridge15 : (q11EdgeS005G011082P02LogP2 * (q11EdgeS005G011082P02LogY ^ 2)) = N3.frac (847372129537285946058264199633952083975044673918664425453045648890625) (45783284443669729173564598204113153872060189540582202616116492130536561409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (45783284443669729173564598204113153872060189540582202616116492130536561409 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (45783284443669729173564598204113153872060189540582202616116492130536561409 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (847372129537285946058264199633952083975044673918664425453045648890625 : Int) * 45783284443669729173564598204113153872060189540582202616116492130536561409 = (847372129537285946058264199633952083975044673918664425453045648890625 : Int) * 45783284443669729173564598204113153872060189540582202616116492130536561409 := by decide +kernel
  have hBridge19 : (q11EdgeS005G011082P02LogP2 * (q11EdgeS005G011082P02LogY ^ 2)) = q11EdgeS005G011082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082P02LogY ^ 2) 2 q11EdgeS005G011082P02LogP2 q11EdgeS005G011082P02LogP3 q11EdgeS005G011082P02LogP2_exact hBridge19
theorem q11EdgeS005G011082P02LogP4_exact : (q11EdgeS005G011082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G011082P02LogP4 := by
  have hBridge1 : q11EdgeS005G011082P02LogP4 = N3.frac (80186064870014324485771585540409498209142604286539451420793927783787946198570498193812890625) (163785679583264547251959697611917353810520567314278255938122868971732403243730208701135879960273921) := by simp only [q11EdgeS005G011082P02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G011082P02LogP3 = N3.frac (847372129537285946058264199633952083975044673918664425453045648890625) (45783284443669729173564598204113153872060189540582202616116492130536561409) := by simp only [q11EdgeS005G011082P02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G011082P02LogY = N3.frac (-307618438015) (1891404817537) := by simp only [q11EdgeS005G011082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1891404817537 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1891404817537 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3577412183802172262746369 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-307618438015 : Int) * (-307618438015 : Int) * (3577412183802172262746369 : Int) = (94629103406788397140225 : Int) * 1891404817537 * 1891404817537 := by decide +kernel
  have hBridge8 : (q11EdgeS005G011082P02LogY * q11EdgeS005G011082P02LogY) = N3.frac (94629103406788397140225) (3577412183802172262746369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082P02LogY ^ 2) = (q11EdgeS005G011082P02LogY * q11EdgeS005G011082P02LogY) := pow_two q11EdgeS005G011082P02LogY
  have hBridge10 : (q11EdgeS005G011082P02LogY ^ 2) = N3.frac (94629103406788397140225) (3577412183802172262746369) := hBridge9.trans hBridge8
  have hInt11 : (45783284443669729173564598204113153872060189540582202616116492130536561409 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3577412183802172262746369 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (163785679583264547251959697611917353810520567314278255938122868971732403243730208701135879960273921 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (847372129537285946058264199633952083975044673918664425453045648890625 : Int) * (94629103406788397140225 : Int) * (163785679583264547251959697611917353810520567314278255938122868971732403243730208701135879960273921 : Int) = (80186064870014324485771585540409498209142604286539451420793927783787946198570498193812890625 : Int) * 45783284443669729173564598204113153872060189540582202616116492130536561409 * 3577412183802172262746369 := by decide +kernel
  have hBridge15 : (q11EdgeS005G011082P02LogP3 * (q11EdgeS005G011082P02LogY ^ 2)) = N3.frac (80186064870014324485771585540409498209142604286539451420793927783787946198570498193812890625) (163785679583264547251959697611917353810520567314278255938122868971732403243730208701135879960273921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (163785679583264547251959697611917353810520567314278255938122868971732403243730208701135879960273921 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (163785679583264547251959697611917353810520567314278255938122868971732403243730208701135879960273921 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (80186064870014324485771585540409498209142604286539451420793927783787946198570498193812890625 : Int) * 163785679583264547251959697611917353810520567314278255938122868971732403243730208701135879960273921 = (80186064870014324485771585540409498209142604286539451420793927783787946198570498193812890625 : Int) * 163785679583264547251959697611917353810520567314278255938122868971732403243730208701135879960273921 := by decide +kernel
  have hBridge19 : (q11EdgeS005G011082P02LogP3 * (q11EdgeS005G011082P02LogY ^ 2)) = q11EdgeS005G011082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082P02LogY ^ 2) 3 q11EdgeS005G011082P02LogP3 q11EdgeS005G011082P02LogP4 q11EdgeS005G011082P02LogP3_exact hBridge19
theorem q11EdgeS005G011082P02LogP5_exact : (q11EdgeS005G011082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G011082P02LogP5 := by
  have hBridge1 : q11EdgeS005G011082P02LogP5 = N3.frac (7587935424368027924694732773579352309360150125194595890565538740830760216964675871864035397127948579507490712890625) (585928885673489283447898885960261118944963400492319368971255124379477683423254190532858243816451403937731029938248988142849) := by simp only [q11EdgeS005G011082P02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G011082P02LogP4 = N3.frac (80186064870014324485771585540409498209142604286539451420793927783787946198570498193812890625) (163785679583264547251959697611917353810520567314278255938122868971732403243730208701135879960273921) := by simp only [q11EdgeS005G011082P02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G011082P02LogY = N3.frac (-307618438015) (1891404817537) := by simp only [q11EdgeS005G011082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1891404817537 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1891404817537 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3577412183802172262746369 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-307618438015 : Int) * (-307618438015 : Int) * (3577412183802172262746369 : Int) = (94629103406788397140225 : Int) * 1891404817537 * 1891404817537 := by decide +kernel
  have hBridge8 : (q11EdgeS005G011082P02LogY * q11EdgeS005G011082P02LogY) = N3.frac (94629103406788397140225) (3577412183802172262746369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082P02LogY ^ 2) = (q11EdgeS005G011082P02LogY * q11EdgeS005G011082P02LogY) := pow_two q11EdgeS005G011082P02LogY
  have hBridge10 : (q11EdgeS005G011082P02LogY ^ 2) = N3.frac (94629103406788397140225) (3577412183802172262746369) := hBridge9.trans hBridge8
  have hInt11 : (163785679583264547251959697611917353810520567314278255938122868971732403243730208701135879960273921 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3577412183802172262746369 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (585928885673489283447898885960261118944963400492319368971255124379477683423254190532858243816451403937731029938248988142849 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (80186064870014324485771585540409498209142604286539451420793927783787946198570498193812890625 : Int) * (94629103406788397140225 : Int) * (585928885673489283447898885960261118944963400492319368971255124379477683423254190532858243816451403937731029938248988142849 : Int) = (7587935424368027924694732773579352309360150125194595890565538740830760216964675871864035397127948579507490712890625 : Int) * 163785679583264547251959697611917353810520567314278255938122868971732403243730208701135879960273921 * 3577412183802172262746369 := by decide +kernel
  have hBridge15 : (q11EdgeS005G011082P02LogP4 * (q11EdgeS005G011082P02LogY ^ 2)) = N3.frac (7587935424368027924694732773579352309360150125194595890565538740830760216964675871864035397127948579507490712890625) (585928885673489283447898885960261118944963400492319368971255124379477683423254190532858243816451403937731029938248988142849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (585928885673489283447898885960261118944963400492319368971255124379477683423254190532858243816451403937731029938248988142849 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (585928885673489283447898885960261118944963400492319368971255124379477683423254190532858243816451403937731029938248988142849 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (7587935424368027924694732773579352309360150125194595890565538740830760216964675871864035397127948579507490712890625 : Int) * 585928885673489283447898885960261118944963400492319368971255124379477683423254190532858243816451403937731029938248988142849 = (7587935424368027924694732773579352309360150125194595890565538740830760216964675871864035397127948579507490712890625 : Int) * 585928885673489283447898885960261118944963400492319368971255124379477683423254190532858243816451403937731029938248988142849 := by decide +kernel
  have hBridge19 : (q11EdgeS005G011082P02LogP4 * (q11EdgeS005G011082P02LogY ^ 2)) = q11EdgeS005G011082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082P02LogY ^ 2) 4 q11EdgeS005G011082P02LogP4 q11EdgeS005G011082P02LogP5 q11EdgeS005G011082P02LogP4_exact hBridge19
theorem q11EdgeS005G011082P02LogP6_exact : (q11EdgeS005G011082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G011082P02LogP6 := by
  have hBridge1 : q11EdgeS005G011082P02LogP6 = N3.frac (718039525916554913275017173608329983403757091690530552258989120447919450717948727323662662554486585589988998060216167009977465293212890625) (2096109134449970622755615168793762512270671722920337984050609388852460031057250362336188439760610357975702369967076093208405839151108320485628065281) := by simp only [q11EdgeS005G011082P02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G011082P02LogP5 = N3.frac (7587935424368027924694732773579352309360150125194595890565538740830760216964675871864035397127948579507490712890625) (585928885673489283447898885960261118944963400492319368971255124379477683423254190532858243816451403937731029938248988142849) := by simp only [q11EdgeS005G011082P02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G011082P02LogY = N3.frac (-307618438015) (1891404817537) := by simp only [q11EdgeS005G011082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1891404817537 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1891404817537 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3577412183802172262746369 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-307618438015 : Int) * (-307618438015 : Int) * (3577412183802172262746369 : Int) = (94629103406788397140225 : Int) * 1891404817537 * 1891404817537 := by decide +kernel
  have hBridge8 : (q11EdgeS005G011082P02LogY * q11EdgeS005G011082P02LogY) = N3.frac (94629103406788397140225) (3577412183802172262746369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082P02LogY ^ 2) = (q11EdgeS005G011082P02LogY * q11EdgeS005G011082P02LogY) := pow_two q11EdgeS005G011082P02LogY
  have hBridge10 : (q11EdgeS005G011082P02LogY ^ 2) = N3.frac (94629103406788397140225) (3577412183802172262746369) := hBridge9.trans hBridge8
  have hInt11 : (585928885673489283447898885960261118944963400492319368971255124379477683423254190532858243816451403937731029938248988142849 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3577412183802172262746369 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2096109134449970622755615168793762512270671722920337984050609388852460031057250362336188439760610357975702369967076093208405839151108320485628065281 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7587935424368027924694732773579352309360150125194595890565538740830760216964675871864035397127948579507490712890625 : Int) * (94629103406788397140225 : Int) * (2096109134449970622755615168793762512270671722920337984050609388852460031057250362336188439760610357975702369967076093208405839151108320485628065281 : Int) = (718039525916554913275017173608329983403757091690530552258989120447919450717948727323662662554486585589988998060216167009977465293212890625 : Int) * 585928885673489283447898885960261118944963400492319368971255124379477683423254190532858243816451403937731029938248988142849 * 3577412183802172262746369 := by decide +kernel
  have hBridge15 : (q11EdgeS005G011082P02LogP5 * (q11EdgeS005G011082P02LogY ^ 2)) = N3.frac (718039525916554913275017173608329983403757091690530552258989120447919450717948727323662662554486585589988998060216167009977465293212890625) (2096109134449970622755615168793762512270671722920337984050609388852460031057250362336188439760610357975702369967076093208405839151108320485628065281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2096109134449970622755615168793762512270671722920337984050609388852460031057250362336188439760610357975702369967076093208405839151108320485628065281 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2096109134449970622755615168793762512270671722920337984050609388852460031057250362336188439760610357975702369967076093208405839151108320485628065281 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (718039525916554913275017173608329983403757091690530552258989120447919450717948727323662662554486585589988998060216167009977465293212890625 : Int) * 2096109134449970622755615168793762512270671722920337984050609388852460031057250362336188439760610357975702369967076093208405839151108320485628065281 = (718039525916554913275017173608329983403757091690530552258989120447919450717948727323662662554486585589988998060216167009977465293212890625 : Int) * 2096109134449970622755615168793762512270671722920337984050609388852460031057250362336188439760610357975702369967076093208405839151108320485628065281 := by decide +kernel
  have hBridge19 : (q11EdgeS005G011082P02LogP5 * (q11EdgeS005G011082P02LogY ^ 2)) = q11EdgeS005G011082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082P02LogY ^ 2) 5 q11EdgeS005G011082P02LogP5 q11EdgeS005G011082P02LogP6 q11EdgeS005G011082P02LogP5_exact hBridge19
def q11EdgeS005G011082P02LogPositive : QI := ⟨((200634657683 : Rat) / 549755813888), ((100317328905 : Rat) / 274877906944)⟩
theorem q11EdgeS005G011082P02LogPositive_exact : logPos q11EdgeS005G011082P02LogArgument q11EdgeS005G011082P02LogK = q11EdgeS005G011082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G011082P02LogArgument q11EdgeS005G011082P02LogK q11EdgeS005G011082P02LogDown q11EdgeS005G011082P02LogUp q11EdgeS005G011082P02LogY q11EdgeS005G011082P02LogH0 q11EdgeS005G011082P02LogP6 q11EdgeS005G011082P02LogPositive
    q11EdgeS005G011082P02LogDown_exact q11EdgeS005G011082P02LogUp_exact q11EdgeS005G011082P02LogY_exact q11EdgeS005G011082P02LogH0_exact q11EdgeS005G011082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G011082P02LogDown = N3.frac (791893189761) (1099511627776) := by simp only [q11EdgeS005G011082P02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G011082P02LogUp = N3.frac (395946594881) (549755813888) := by simp only [q11EdgeS005G011082P02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G011082P02LogY = N3.frac (-307618438015) (1891404817537) := by simp only [q11EdgeS005G011082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G011082P02LogH0 = N3.frac (58526697201576475649986229489204116118691675891736812670599932322522805155456502169089460706356100386814938353643310744237476) (58006959681675439061341989710065850775551376648739617528154257313568290658902164862752966137828688989835371963886649826142051) := by simp only [q11EdgeS005G011082P02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G011082P02LogP6 = N3.frac (718039525916554913275017173608329983403757091690530552258989120447919450717948727323662662554486585589988998060216167009977465293212890625) (2096109134449970622755615168793762512270671722920337984050609388852460031057250362336188439760610357975702369967076093208405839151108320485628065281) := by simp only [q11EdgeS005G011082P02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (791893189761 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G011082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1891404817537 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-307618438015 : Int) * 1 < (0 : Int) * 1891404817537 := by decide +kernel
  have hBridge16 : q11EdgeS005G011082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G011082P02LogY) = N3.frac (307618438015) (1891404817537) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-307618438015) (1891404817537))
  have hInt18 : (1891404817537 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (58006959681675439061341989710065850775551376648739617528154257313568290658902164862752966137828688989835371963886649826142051 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (109714642992595449420271908597923632018386421490878518831861770014559380588089830636969566565425411092183492557023554267764418744297948387 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-307618438015 : Int) * (58526697201576475649986229489204116118691675891736812670599932322522805155456502169089460706356100386814938353643310744237476 : Int) * (109714642992595449420271908597923632018386421490878518831861770014559380588089830636969566565425411092183492557023554267764418744297948387 : Int) = (-18003891175325827035017445771728301505940617683198710559204611894019176526137718451530759317287982183358548637216270935595599529346050140 : Int) * 1891404817537 * 58006959681675439061341989710065850775551376648739617528154257313568290658902164862752966137828688989835371963886649826142051 := by decide +kernel
  have hBridge22 : (q11EdgeS005G011082P02LogY * q11EdgeS005G011082P02LogH0) = N3.frac (-18003891175325827035017445771728301505940617683198710559204611894019176526137718451530759317287982183358548637216270935595599529346050140) (109714642992595449420271908597923632018386421490878518831861770014559380588089830636969566565425411092183492557023554267764418744297948387) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (109714642992595449420271908597923632018386421490878518831861770014559380588089830636969566565425411092183492557023554267764418744297948387 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (109714642992595449420271908597923632018386421490878518831861770014559380588089830636969566565425411092183492557023554267764418744297948387 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-18003891175325827035017445771728301505940617683198710559204611894019176526137718451530759317287982183358548637216270935595599529346050140 : Int) * (109714642992595449420271908597923632018386421490878518831861770014559380588089830636969566565425411092183492557023554267764418744297948387 : Int) = (-36007782350651654070034891543456603011881235366397421118409223788038353052275436903061518634575964366717097274432541871191199058692100280 : Int) * 1 * 109714642992595449420271908597923632018386421490878518831861770014559380588089830636969566565425411092183492557023554267764418744297948387 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G011082P02LogY * q11EdgeS005G011082P02LogH0)) = N3.frac (-36007782350651654070034891543456603011881235366397421118409223788038353052275436903061518634575964366717097274432541871191199058692100280) (109714642992595449420271908597923632018386421490878518831861770014559380588089830636969566565425411092183492557023554267764418744297948387) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1891404817537 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (2096109134449970622755615168793762512270671722920337984050609388852460031057250362336188439760610357975702369967076093208405839151108320485628065281 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3964590914981985686588094568474555840905020573646567285509613267296146246855423974775405632957465950086785593746996026772239651114247403879441870043656129632897 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (307618438015 : Int) * (718039525916554913275017173608329983403757091690530552258989120447919450717948727323662662554486585589988998060216167009977465293212890625 : Int) * (3964590914981985686588094568474555840905020573646567285509613267296146246855423974775405632957465950086785593746996026772239651114247403879441870043656129632897 : Int) = (220882197395481733651634571067694550887354629628320144252545562975067678586392157824162259603787193289463022804318562208859640793847023394925537109375 : Int) * 1891404817537 * 2096109134449970622755615168793762512270671722920337984050609388852460031057250362336188439760610357975702369967076093208405839151108320485628065281 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G011082P02LogY) * q11EdgeS005G011082P02LogP6) = N3.frac (220882197395481733651634571067694550887354629628320144252545562975067678586392157824162259603787193289463022804318562208859640793847023394925537109375) (3964590914981985686588094568474555840905020573646567285509613267296146246855423974775405632957465950086785593746996026772239651114247403879441870043656129632897) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1891404817537 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1891404817537 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (3577412183802172262746369 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-307618438015 : Int) * (-307618438015 : Int) * (3577412183802172262746369 : Int) = (94629103406788397140225 : Int) * 1891404817537 * 1891404817537 := by decide +kernel
  have hBridge37 : (q11EdgeS005G011082P02LogY * q11EdgeS005G011082P02LogY) = N3.frac (94629103406788397140225) (3577412183802172262746369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G011082P02LogY ^ 2) = (q11EdgeS005G011082P02LogY * q11EdgeS005G011082P02LogY) := pow_two q11EdgeS005G011082P02LogY
  have hBridge39 : (q11EdgeS005G011082P02LogY ^ 2) = N3.frac (94629103406788397140225) (3577412183802172262746369) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (3577412183802172262746369 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (3577412183802172262746369 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 3577412183802172262746369 - (94629103406788397140225 : Int) * 1) * (3577412183802172262746369 : Int) = (3482783080395383865606144 : Int) * 1 * 3577412183802172262746369 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G011082P02LogY ^ 2)) = N3.frac (3482783080395383865606144) (3577412183802172262746369) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3964590914981985686588094568474555840905020573646567285509613267296146246855423974775405632957465950086785593746996026772239651114247403879441870043656129632897 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (3577412183802172262746369 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (3859720225113448446322517575752099407995530808460881576987928965605481061216134611668012528289140365368979227232143140633200845692789567592279367072386983657472 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (3482783080395383865606144 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (220882197395481733651634571067694550887354629628320144252545562975067678586392157824162259603787193289463022804318562208859640793847023394925537109375 : Int) * 3577412183802172262746369 * (3859720225113448446322517575752099407995530808460881576987928965605481061216134611668012528289140365368979227232143140633200845692789567592279367072386983657472 : Int) = (220882197395481733651634571067694550887354629628320144252545562975067678586392157824162259603787193289463022804318562208859640793847023394925537109375 : Int) * 3964590914981985686588094568474555840905020573646567285509613267296146246855423974775405632957465950086785593746996026772239651114247403879441870043656129632897 * (3482783080395383865606144 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G011082P02LogY) * q11EdgeS005G011082P02LogP6) / ((1 : Rat) - (q11EdgeS005G011082P02LogY ^ 2))) = N3.frac (220882197395481733651634571067694550887354629628320144252545562975067678586392157824162259603787193289463022804318562208859640793847023394925537109375) (3859720225113448446322517575752099407995530808460881576987928965605481061216134611668012528289140365368979227232143140633200845692789567592279367072386983657472) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (3859720225113448446322517575752099407995530808460881576987928965605481061216134611668012528289140365368979227232143140633200845692789567592279367072386983657472 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (1929860112556724223161258787876049703997765404230440788493964482802740530608067305834006264144570182684489613616071570316600422846394783796139683536193491828736 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (220882197395481733651634571067694550887354629628320144252545562975067678586392157824162259603787193289463022804318562208859640793847023394925537109375 : Int) * (1929860112556724223161258787876049703997765404230440788493964482802740530608067305834006264144570182684489613616071570316600422846394783796139683536193491828736 : Int) = (220882197395481733651634571067694550887354629628320144252545562975067678586392157824162259603787193289463022804318562208859640793847023394925537109375 : Int) * 1 * 3859720225113448446322517575752099407995530808460881576987928965605481061216134611668012528289140365368979227232143140633200845692789567592279367072386983657472 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G011082P02LogY) * q11EdgeS005G011082P02LogP6) / ((1 : Rat) - (q11EdgeS005G011082P02LogY ^ 2)))) = N3.frac (220882197395481733651634571067694550887354629628320144252545562975067678586392157824162259603787193289463022804318562208859640793847023394925537109375) (1929860112556724223161258787876049703997765404230440788493964482802740530608067305834006264144570182684489613616071570316600422846394783796139683536193491828736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G011082P02LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G011082P02LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G011082P02LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G011082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((395946594881 : Int) * 1099511627776 - (791893189761 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G011082P02LogUp - q11EdgeS005G011082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (791893189761 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (791893189761 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (791893189761 : Int) = (1 : Int) * 1099511627776 * (791893189761 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G011082P02LogUp - q11EdgeS005G011082P02LogDown) / q11EdgeS005G011082P02LogDown) = N3.frac (1) (791893189761) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (109714642992595449420271908597923632018386421490878518831861770014559380588089830636969566565425411092183492557023554267764418744297948387 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (1929860112556724223161258787876049703997765404230440788493964482802740530608067305834006264144570182684489613616071570316600422846394783796139683536193491828736 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (63685383714371899364321539999909640231926258339604546020300827932490437510066221092522206716770816028588157249330361820447813953931027865272609556694385230348288 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-36007782350651654070034891543456603011881235366397421118409223788038353052275436903061518634575964366717097274432541871191199058692100280 : Int) * 1929860112556724223161258787876049703997765404230440788493964482802740530608067305834006264144570182684489613616071570316600422846394783796139683536193491828736 - (220882197395481733651634571067694550887354629628320144252545562975067678586392157824162259603787193289463022804318562208859640793847023394925537109375 : Int) * 109714642992595449420271908597923632018386421490878518831861770014559380588089830636969566565425411092183492557023554267764418744297948387) * (63685383714371899364321539999909640231926258339604546020300827932490437510066221092522206716770816028588157249330361820447813953931027865272609556694385230348288 : Int) = (-20901215862857296505190229336702693177232573839601326404902058784112727308326038807919305551434089178218762397345458095446132523499754959968389274683517163296095 : Int) * 109714642992595449420271908597923632018386421490878518831861770014559380588089830636969566565425411092183492557023554267764418744297948387 * 1929860112556724223161258787876049703997765404230440788493964482802740530608067305834006264144570182684489613616071570316600422846394783796139683536193491828736 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G011082P02LogY * q11EdgeS005G011082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G011082P02LogY) * q11EdgeS005G011082P02LogP6) / ((1 : Rat) - (q11EdgeS005G011082P02LogY ^ 2))))) = N3.frac (-20901215862857296505190229336702693177232573839601326404902058784112727308326038807919305551434089178218762397345458095446132523499754959968389274683517163296095) (63685383714371899364321539999909640231926258339604546020300827932490437510066221092522206716770816028588157249330361820447813953931027865272609556694385230348288) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G011082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (63685383714371899364321539999909640231926258339604546020300827932490437510066221092522206716770816028588157249330361820447813953931027865272609556694385230348288 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (30367557389436673814926881790118045917475823564340851793432630506749361758263693376790145262132080091756895661034756574844271637883676464687638071391289344000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-20901215862857296505190229336702693177232573839601326404902058784112727308326038807919305551434089178218762397345458095446132523499754959968389274683517163296095 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 63685383714371899364321539999909640231926258339604546020300827932490437510066221092522206716770816028588157249330361820447813953931027865272609556694385230348288) * (30367557389436673814926881790118045917475823564340851793432630506749361758263693376790145262132080091756895661034756574844271637883676464687638071391289344000000000000000000000 : Int) = (11082710409945413064821903546741907372412206529690812755654634015901285595332249820035321399443120710020918104947956999499834595411015272751760269297202314487333291312125655573 : Int) * 63685383714371899364321539999909640231926258339604546020300827932490437510066221092522206716770816028588157249330361820447813953931027865272609556694385230348288 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G011082P02LogY * q11EdgeS005G011082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G011082P02LogY) * q11EdgeS005G011082P02LogP6) / ((1 : Rat) - (q11EdgeS005G011082P02LogY ^ 2))))) + ((q11EdgeS005G011082P02LogK : Rat) * L2.lo)) = N3.frac (11082710409945413064821903546741907372412206529690812755654634015901285595332249820035321399443120710020918104947956999499834595411015272751760269297202314487333291312125655573) (30367557389436673814926881790118045917475823564340851793432630506749361758263693376790145262132080091756895661034756574844271637883676464687638071391289344000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (109714642992595449420271908597923632018386421490878518831861770014559380588089830636969566565425411092183492557023554267764418744297948387 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (1929860112556724223161258787876049703997765404230440788493964482802740530608067305834006264144570182684489613616071570316600422846394783796139683536193491828736 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (63685383714371899364321539999909640231926258339604546020300827932490437510066221092522206716770816028588157249330361820447813953931027865272609556694385230348288 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-36007782350651654070034891543456603011881235366397421118409223788038353052275436903061518634575964366717097274432541871191199058692100280 : Int) * 1929860112556724223161258787876049703997765404230440788493964482802740530608067305834006264144570182684489613616071570316600422846394783796139683536193491828736 + (220882197395481733651634571067694550887354629628320144252545562975067678586392157824162259603787193289463022804318562208859640793847023394925537109375 : Int) * 109714642992595449420271908597923632018386421490878518831861770014559380588089830636969566565425411092183492557023554267764418744297948387) * (63685383714371899364321539999909640231926258339604546020300827932490437510066221092522206716770816028588157249330361820447813953931027865272609556694385230348288 : Int) = (-20901215848279071477088434915694811486764733481035920849432929263444720151971572021217423135039380044368807640240898590361107417715018667574485730618431714077345 : Int) * 109714642992595449420271908597923632018386421490878518831861770014559380588089830636969566565425411092183492557023554267764418744297948387 * 1929860112556724223161258787876049703997765404230440788493964482802740530608067305834006264144570182684489613616071570316600422846394783796139683536193491828736 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G011082P02LogY * q11EdgeS005G011082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G011082P02LogY) * q11EdgeS005G011082P02LogP6) / ((1 : Rat) - (q11EdgeS005G011082P02LogY ^ 2))))) = N3.frac (-20901215848279071477088434915694811486764733481035920849432929263444720151971572021217423135039380044368807640240898590361107417715018667574485730618431714077345) (63685383714371899364321539999909640231926258339604546020300827932490437510066221092522206716770816028588157249330361820447813953931027865272609556694385230348288) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (63685383714371899364321539999909640231926258339604546020300827932490437510066221092522206716770816028588157249330361820447813953931027865272609556694385230348288 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (791893189761 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (63685383714371899364321539999909640231926258339604546020300827932490437510066221092522206716770816028588157249330361820447813953931027865272609556694385230348288 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-20901215848279071477088434915694811486764733481035920849432929263444720151971572021217423135039380044368807640240898590361107417715018667574485730618431714077345 : Int) * 791893189761 + (1 : Int) * 63685383714371899364321539999909640231926258339604546020300827932490437510066221092522206716770816028588157249330361820447813953931027865272609556694385230348288) * (63685383714371899364321539999909640231926258339604546020300827932490437510066221092522206716770816028588157249330361820447813953931027865272609556694385230348288 : Int) = (-20901215848198649793283334026023389192261380612679738124996654950793325348770683533370875837811269002330058254006311498433474251945336849029127381852213311679137 : Int) * 63685383714371899364321539999909640231926258339604546020300827932490437510066221092522206716770816028588157249330361820447813953931027865272609556694385230348288 * 791893189761 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G011082P02LogY * q11EdgeS005G011082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G011082P02LogY) * q11EdgeS005G011082P02LogP6) / ((1 : Rat) - (q11EdgeS005G011082P02LogY ^ 2))))) + ((q11EdgeS005G011082P02LogUp - q11EdgeS005G011082P02LogDown) / q11EdgeS005G011082P02LogDown)) = N3.frac (-20901215848198649793283334026023389192261380612679738124996654950793325348770683533370875837811269002330058254006311498433474251945336849029127381852213311679137) (63685383714371899364321539999909640231926258339604546020300827932490437510066221092522206716770816028588157249330361820447813953931027865272609556694385230348288) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G011082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (63685383714371899364321539999909640231926258339604546020300827932490437510066221092522206716770816028588157249330361820447813953931027865272609556694385230348288 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (30367557389436673814926881790118045917475823564340851793432630506749361758263693376790145262132080091756895661034756574844271637883676464687638071391289344000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-20901215848198649793283334026023389192261380612679738124996654950793325348770683533370875837811269002330058254006311498433474251945336849029127381852213311679137 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 63685383714371899364321539999909640231926258339604546020300827932490437510066221092522206716770816028588157249330361820447813953931027865272609556694385230348288) * (30367557389436673814926881790118045917475823564340851793432630506749361758263693376790145262132080091756895661034756574844271637883676464687638071391289344000000000000000000000 : Int) = (11082710416935200506061537438035278517820605523622343670026758731543740937422692526372735259350693645593173406450145402172242903823447215100102071315003064972863481568575538667 : Int) * 63685383714371899364321539999909640231926258339604546020300827932490437510066221092522206716770816028588157249330361820447813953931027865272609556694385230348288 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G011082P02LogY * q11EdgeS005G011082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G011082P02LogY) * q11EdgeS005G011082P02LogP6) / ((1 : Rat) - (q11EdgeS005G011082P02LogY ^ 2))))) + ((q11EdgeS005G011082P02LogUp - q11EdgeS005G011082P02LogDown) / q11EdgeS005G011082P02LogDown)) + ((q11EdgeS005G011082P02LogK : Rat) * L2.hi)) = N3.frac (11082710416935200506061537438035278517820605523622343670026758731543740937422692526372735259350693645593173406450145402172242903823447215100102071315003064972863481568575538667) (30367557389436673814926881790118045917475823564340851793432630506749361758263693376790145262132080091756895661034756574844271637883676464687638071391289344000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (30367557389436673814926881790118045917475823564340851793432630506749361758263693376790145262132080091756895661034756574844271637883676464687638071391289344000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (401269315366 : Int) * 30367557389436673814926881790118045917475823564340851793432630506749361758263693376790145262132080091756895661034756574844271637883676464687638071391289344000000000000000000000 ≤ (11082710409945413064821903546741907372412206529690812755654634015901285595332249820035321399443120710020918104947956999499834595411015272751760269297202314487333291312125655573 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (11082710409945413064821903546741907372412206529690812755654634015901285595332249820035321399443120710020918104947956999499834595411015272751760269297202314487333291312125655573 : Int) * 1099511627776 < ((401269315366 : Int)+1) * 30367557389436673814926881790118045917475823564340851793432630506749361758263693376790145262132080091756895661034756574844271637883676464687638071391289344000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G011082P02LogY * q11EdgeS005G011082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G011082P02LogY) * q11EdgeS005G011082P02LogP6) / ((1 : Rat) - (q11EdgeS005G011082P02LogY ^ 2))))) + ((q11EdgeS005G011082P02LogK : Rat) * L2.lo))) = N3.frac (401269315366) 1099511627776 := root129_rdn_cert (401269315366 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (30367557389436673814926881790118045917475823564340851793432630506749361758263693376790145262132080091756895661034756574844271637883676464687638071391289344000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((401269315620 : Int)-1) * 30367557389436673814926881790118045917475823564340851793432630506749361758263693376790145262132080091756895661034756574844271637883676464687638071391289344000000000000000000000 < (11082710416935200506061537438035278517820605523622343670026758731543740937422692526372735259350693645593173406450145402172242903823447215100102071315003064972863481568575538667 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (11082710416935200506061537438035278517820605523622343670026758731543740937422692526372735259350693645593173406450145402172242903823447215100102071315003064972863481568575538667 : Int) * 1099511627776 ≤ (401269315620 : Int) * 30367557389436673814926881790118045917475823564340851793432630506749361758263693376790145262132080091756895661034756574844271637883676464687638071391289344000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G011082P02LogY * q11EdgeS005G011082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G011082P02LogY) * q11EdgeS005G011082P02LogP6) / ((1 : Rat) - (q11EdgeS005G011082P02LogY ^ 2))))) + ((q11EdgeS005G011082P02LogUp - q11EdgeS005G011082P02LogDown) / q11EdgeS005G011082P02LogDown)) + ((q11EdgeS005G011082P02LogK : Rat) * L2.hi))) = N3.frac (401269315620) 1099511627776 := root129_rup_cert (401269315620 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G011082P02LogPositive.lo = N3.frac (200634657683) (549755813888) := by simp only [q11EdgeS005G011082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G011082P02LogPositive.hi = N3.frac (100317328905) (274877906944) := by simp only [q11EdgeS005G011082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (401269315366 : Int) * 549755813888 = (200634657683 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G011082P02LogY * q11EdgeS005G011082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G011082P02LogY) * q11EdgeS005G011082P02LogP6) / ((1 : Rat) - (q11EdgeS005G011082P02LogY ^ 2))))) + ((q11EdgeS005G011082P02LogK : Rat) * L2.lo))) = q11EdgeS005G011082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (401269315620 : Int) * 274877906944 = (100317328905 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G011082P02LogY * q11EdgeS005G011082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G011082P02LogY) * q11EdgeS005G011082P02LogP6) / ((1 : Rat) - (q11EdgeS005G011082P02LogY ^ 2))))) + ((q11EdgeS005G011082P02LogUp - q11EdgeS005G011082P02LogDown) / q11EdgeS005G011082P02LogDown)) + ((q11EdgeS005G011082P02LogK : Rat) * L2.hi))) = q11EdgeS005G011082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G011082P02LogValue : QI := ⟨((200634657683 : Rat) / 549755813888), ((100317328905 : Rat) / 274877906944)⟩
theorem q11EdgeS005G011082P02LogValue_exact : logI q11EdgeS005G011082P02LogArgument = q11EdgeS005G011082P02LogValue := by
  refine q11LogI082_exact q11EdgeS005G011082P02LogArgument q11EdgeS005G011082P02LogK q11EdgeS005G011082P02LogPositive q11EdgeS005G011082P02LogValue q11EdgeS005G011082P02LogK_exact q11EdgeS005G011082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G011082P02LogArgument = N3.frac (818668009664243209327853956945293444767801) (568343690507555038615793327924970025000000) := by simp only [q11EdgeS005G011082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (568343690507555038615793327924970025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 568343690507555038615793327924970025000000 < (818668009664243209327853956945293444767801 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G011082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G011082P02LogPositive.lo = N3.frac (200634657683) (549755813888) := by simp only [q11EdgeS005G011082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G011082P02LogPositive.hi = N3.frac (100317328905) (274877906944) := by simp only [q11EdgeS005G011082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G011082P02LogValue.lo = N3.frac (200634657683) (549755813888) := by simp only [q11EdgeS005G011082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G011082P02LogValue.hi = N3.frac (100317328905) (274877906944) := by simp only [q11EdgeS005G011082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (200634657683 : Int) * 549755813888 = (200634657683 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G011082P02LogPositive.lo = q11EdgeS005G011082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (100317328905 : Int) * 274877906944 = (100317328905 : Int) * 274877906944 := by decide +kernel
  have hBridge20 : q11EdgeS005G011082P02LogPositive.hi = q11EdgeS005G011082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G011082P02AtanMagnitude : Rat := ((308760999815911627349 : Rat) / 850490831612500000000)
def q11EdgeS005G011082P02AtanReduced : Rat := ((308760999815911627349 : Rat) / 850490831612500000000)
def q11EdgeS005G011082P02AtanRatio : Rat := ((384553167651146509396 : Rat) / 3710724326265911627349)
def q11EdgeS005G011082P02AtanDown : Rat := ((113945591791 : Rat) / 1099511627776)
def q11EdgeS005G011082P02AtanUp : Rat := ((7121599487 : Rat) / 68719476736)
def q11EdgeS005G011082P02AtanIndex : Nat := 1
theorem q11EdgeS005G011082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G011082P02AtanArgument = q11EdgeS005G011082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS005G011082P02AtanArgument = N3.frac (308760999815911627349) (850490831612500000000) := by simp only [q11EdgeS005G011082P02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (850490831612500000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 850490831612500000000 ≤ (308760999815911627349 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G011082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G011082P02AtanMagnitude = N3.frac (308760999815911627349) (850490831612500000000) := by simp only [q11EdgeS005G011082P02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (850490831612500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (850490831612500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (308760999815911627349 : Int) * 850490831612500000000 = (308760999815911627349 : Int) * 850490831612500000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G011082P02AtanArgument = q11EdgeS005G011082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G011082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS005G011082P02AtanMagnitude = q11EdgeS005G011082P02AtanReduced := by
  have hBridge1 : q11EdgeS005G011082P02AtanMagnitude = N3.frac (308760999815911627349) (850490831612500000000) := by simp only [q11EdgeS005G011082P02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (850490831612500000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (308760999815911627349 : Int) * 1 ≤ (1 : Int) * 850490831612500000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G011082P02AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G011082P02AtanReduced = N3.frac (308760999815911627349) (850490831612500000000) := by simp only [q11EdgeS005G011082P02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (850490831612500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (850490831612500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (308760999815911627349 : Int) * 850490831612500000000 = (308760999815911627349 : Int) * 850490831612500000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G011082P02AtanMagnitude = q11EdgeS005G011082P02AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G011082P02AtanIndex_exact : atIdx q11EdgeS005G011082P02AtanReduced = q11EdgeS005G011082P02AtanIndex := by
  have hBridge1 : q11EdgeS005G011082P02AtanReduced = N3.frac (308760999815911627349) (850490831612500000000) := by simp only [q11EdgeS005G011082P02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt12 : (1 : Int) * 850490831612500000000 ≤ (308760999815911627349 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G011082P02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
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
  have hInt24 : (308760999815911627349 : Int) * 8 < (3 : Int) * 850490831612500000000 := by decide +kernel
  have hBridge25 : q11EdgeS005G011082P02AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G011082P02AtanIndex]
theorem q11EdgeS005G011082P02AtanRatio_exact : (q11EdgeS005G011082P02AtanReduced - (q11EdgeS005G011082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS005G011082P02AtanReduced * ((q11EdgeS005G011082P02AtanIndex : Rat) / 4)) = q11EdgeS005G011082P02AtanRatio := by
  have hBridge1 : q11EdgeS005G011082P02AtanReduced = N3.frac (308760999815911627349) (850490831612500000000) := by simp only [q11EdgeS005G011082P02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G011082P02AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G011082P02AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G011082P02AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G011082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (850490831612500000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (850490831612500000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((308760999815911627349 : Int) * 4 - (1 : Int) * 850490831612500000000) * (850490831612500000000 : Int) = (96138291912786627349 : Int) * 850490831612500000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G011082P02AtanReduced - ((q11EdgeS005G011082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (96138291912786627349) (850490831612500000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (850490831612500000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3401963326450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (308760999815911627349 : Int) * (1 : Int) * (3401963326450000000000 : Int) = (308760999815911627349 : Int) * 850490831612500000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G011082P02AtanReduced * ((q11EdgeS005G011082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (308760999815911627349) (3401963326450000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (3401963326450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3401963326450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 3401963326450000000000 + (308760999815911627349 : Int) * 1) * (3401963326450000000000 : Int) = (3710724326265911627349 : Int) * 1 * 3401963326450000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G011082P02AtanReduced * ((q11EdgeS005G011082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (3710724326265911627349) (3401963326450000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (850490831612500000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (3401963326450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3710724326265911627349 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3710724326265911627349 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (96138291912786627349 : Int) * 3401963326450000000000 * (3710724326265911627349 : Int) = (384553167651146509396 : Int) * 850490831612500000000 * (3710724326265911627349 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G011082P02AtanReduced - ((q11EdgeS005G011082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G011082P02AtanReduced * ((q11EdgeS005G011082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (384553167651146509396) (3710724326265911627349) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G011082P02AtanRatio = N3.frac (384553167651146509396) (3710724326265911627349) := by simp only [q11EdgeS005G011082P02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (3710724326265911627349 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (3710724326265911627349 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (384553167651146509396 : Int) * 3710724326265911627349 = (384553167651146509396 : Int) * 3710724326265911627349 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G011082P02AtanReduced - ((q11EdgeS005G011082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G011082P02AtanReduced * ((q11EdgeS005G011082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G011082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G011082P02AtanDown_exact : rdn q11EdgeS005G011082P02AtanRatio = q11EdgeS005G011082P02AtanDown := by
  have hBridge1 : q11EdgeS005G011082P02AtanRatio = N3.frac (384553167651146509396) (3710724326265911627349) := by simp only [q11EdgeS005G011082P02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (3710724326265911627349 : Nat) := by decide +kernel
  have hInt3 : (113945591791 : Int) * 3710724326265911627349 ≤ (384553167651146509396 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (384553167651146509396 : Int) * 1099511627776 < ((113945591791 : Int)+1) * 3710724326265911627349 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G011082P02AtanRatio) = N3.frac (113945591791) 1099511627776 := root129_rdn_cert (113945591791 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G011082P02AtanDown = N3.frac (113945591791) (1099511627776) := by simp only [q11EdgeS005G011082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (113945591791 : Int) * 1099511627776 = (113945591791 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G011082P02AtanRatio) = q11EdgeS005G011082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G011082P02AtanUp_exact : rup q11EdgeS005G011082P02AtanRatio = q11EdgeS005G011082P02AtanUp := by
  have hBridge1 : q11EdgeS005G011082P02AtanRatio = N3.frac (384553167651146509396) (3710724326265911627349) := by simp only [q11EdgeS005G011082P02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (3710724326265911627349 : Nat) := by decide +kernel
  have hInt3 : ((113945591792 : Int)-1) * 3710724326265911627349 < (384553167651146509396 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (384553167651146509396 : Int) * 1099511627776 ≤ (113945591792 : Int) * 3710724326265911627349 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G011082P02AtanRatio) = N3.frac (113945591792) 1099511627776 := root129_rup_cert (113945591792 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G011082P02AtanUp = N3.frac (7121599487) (68719476736) := by simp only [q11EdgeS005G011082P02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (113945591792 : Int) * 68719476736 = (7121599487 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G011082P02AtanRatio) = q11EdgeS005G011082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G011082P02AtanH0 : Rat := ((8915669283010894229887611484863513888248953023652597447681485043396936463277944620251461618159831237544121725943288719727333 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G011082P02AtanH1 : Rat := ((2451288528288893234909948882991001052651854217434535198892963550434073928822227785799479167717839547 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G011082P02AtanH2 : Rat := ((1215109889810180956352102086084727581602005410521794592379107335769733059493 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G011082P02AtanH3 : Rat := ((143490674328684914301885537821681762699255373318655 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G011082P02AtanH4 : Rat := ((13181331634763510062478807 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G011082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G011082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G011082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G011082P02AtanP1 : Rat := ((12983597888601206587681 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G011082P02AtanP2 : Rat := ((168573814132889709708494886196527031940957761 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G011082P02AtanP3 : Rat := ((2188694617249239073875353054325791592592180172043106877753763942241 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G011082P02AtanP4 : Rat := ((28417130811310046431487297277697070668028337106505862301640427504542724016876689986133121 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G011082P02AtanP5 : Rat := ((368956599601829411607792729729923985179220963302516376535212616022789720099931257692851699344361644884624682401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G011082P02AtanP6 : Rat := ((4790384127575793127736221233900980943322724480464993384041006874281803284376461339677577846064854888181024839562595863336693584102081 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G011082P02AtanH6_exact : hsum (-q11EdgeS005G011082P02AtanDown ^ 2) 6 0 = q11EdgeS005G011082P02AtanH6 := by
  have hBridge1 : q11EdgeS005G011082P02AtanDown = N3.frac (113945591791) (1099511627776) := by simp only [q11EdgeS005G011082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (113945591791 : Int) * (113945591791 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12983597888601206587681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G011082P02AtanDown * q11EdgeS005G011082P02AtanDown) = N3.frac (12983597888601206587681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082P02AtanDown ^ 2) = (q11EdgeS005G011082P02AtanDown * q11EdgeS005G011082P02AtanDown) := pow_two q11EdgeS005G011082P02AtanDown
  have hBridge8 : (q11EdgeS005G011082P02AtanDown ^ 2) = N3.frac (12983597888601206587681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G011082P02AtanDown ^ 2)) = N3.frac (-12983597888601206587681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12983597888601206587681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G011082P02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G011082P02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G011082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G011082P02AtanH5_exact : hsum (-q11EdgeS005G011082P02AtanDown ^ 2) 5 1 = q11EdgeS005G011082P02AtanH5 := by
  have hBridge1 : q11EdgeS005G011082P02AtanDown = N3.frac (113945591791) (1099511627776) := by simp only [q11EdgeS005G011082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (113945591791 : Int) * (113945591791 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12983597888601206587681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G011082P02AtanDown * q11EdgeS005G011082P02AtanDown) = N3.frac (12983597888601206587681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082P02AtanDown ^ 2) = (q11EdgeS005G011082P02AtanDown * q11EdgeS005G011082P02AtanDown) := pow_two q11EdgeS005G011082P02AtanDown
  have hBridge8 : (q11EdgeS005G011082P02AtanDown ^ 2) = N3.frac (12983597888601206587681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G011082P02AtanDown ^ 2)) = N3.frac (-12983597888601206587681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12983597888601206587681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G011082P02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G011082P02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G011082P02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G011082P02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-12983597888601206587681 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G011082P02AtanDown ^ 2)) * q11EdgeS005G011082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G011082P02AtanDown ^ 2)) * q11EdgeS005G011082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G011082P02AtanDown ^ 2)) * q11EdgeS005G011082P02AtanH6)) = q11EdgeS005G011082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G011082P02AtanDown ^ 2) 5 0 q11EdgeS005G011082P02AtanH6 q11EdgeS005G011082P02AtanH5 q11EdgeS005G011082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_aace6c2033d11141 : q11EdgeS005G011082P02AtanH4 = N3.frac (13181331634763510062478807) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G011082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082P02AtanH4_exact : hsum (-q11EdgeS005G011082P02AtanDown ^ 2) 4 2 = q11EdgeS005G011082P02AtanH4 := by
  have hBridge1 : q11EdgeS005G011082P02AtanDown = N3.frac (113945591791) (1099511627776) := by simp only [q11EdgeS005G011082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (113945591791 : Int) * (113945591791 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12983597888601206587681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G011082P02AtanDown * q11EdgeS005G011082P02AtanDown) = N3.frac (12983597888601206587681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082P02AtanDown ^ 2) = (q11EdgeS005G011082P02AtanDown * q11EdgeS005G011082P02AtanDown) := pow_two q11EdgeS005G011082P02AtanDown
  have hBridge8 : (q11EdgeS005G011082P02AtanDown ^ 2) = N3.frac (12983597888601206587681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G011082P02AtanDown ^ 2)) = N3.frac (-12983597888601206587681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12983597888601206587681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G011082P02AtanH4 = N3.frac (13181331634763510062478807) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_aace6c2033d11141
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G011082P02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G011082P02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-12983597888601206587681 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-12983597888601206587681 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G011082P02AtanDown ^ 2)) * q11EdgeS005G011082P02AtanH5) = N3.frac (-12983597888601206587681) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-12983597888601206587681 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13181331634763510062478807 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G011082P02AtanDown ^ 2)) * q11EdgeS005G011082P02AtanH5)) = N3.frac (13181331634763510062478807) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13181331634763510062478807 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13181331634763510062478807 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G011082P02AtanDown ^ 2)) * q11EdgeS005G011082P02AtanH5)) = q11EdgeS005G011082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G011082P02AtanDown ^ 2) 4 1 q11EdgeS005G011082P02AtanH5 q11EdgeS005G011082P02AtanH4 q11EdgeS005G011082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_4cc48e9914749973 : q11EdgeS005G011082P02AtanH3 = N3.frac (143490674328684914301885537821681762699255373318655) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G011082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082P02AtanH3_exact : hsum (-q11EdgeS005G011082P02AtanDown ^ 2) 3 3 = q11EdgeS005G011082P02AtanH3 := by
  have hBridge1 : q11EdgeS005G011082P02AtanDown = N3.frac (113945591791) (1099511627776) := by simp only [q11EdgeS005G011082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (113945591791 : Int) * (113945591791 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12983597888601206587681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G011082P02AtanDown * q11EdgeS005G011082P02AtanDown) = N3.frac (12983597888601206587681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082P02AtanDown ^ 2) = (q11EdgeS005G011082P02AtanDown * q11EdgeS005G011082P02AtanDown) := pow_two q11EdgeS005G011082P02AtanDown
  have hBridge8 : (q11EdgeS005G011082P02AtanDown ^ 2) = N3.frac (12983597888601206587681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G011082P02AtanDown ^ 2)) = N3.frac (-12983597888601206587681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12983597888601206587681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G011082P02AtanH3 = N3.frac (143490674328684914301885537821681762699255373318655) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4cc48e9914749973
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G011082P02AtanH4 = N3.frac (13181331634763510062478807) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_aace6c2033d11141
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-12983597888601206587681 : Int) * (13181331634763510062478807 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-171141109582067800039894373890036606668849776567 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G011082P02AtanDown ^ 2)) * q11EdgeS005G011082P02AtanH4) = N3.frac (-171141109582067800039894373890036606668849776567) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-171141109582067800039894373890036606668849776567 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143490674328684914301885537821681762699255373318655 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G011082P02AtanDown ^ 2)) * q11EdgeS005G011082P02AtanH4)) = N3.frac (143490674328684914301885537821681762699255373318655) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143490674328684914301885537821681762699255373318655 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143490674328684914301885537821681762699255373318655 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G011082P02AtanDown ^ 2)) * q11EdgeS005G011082P02AtanH4)) = q11EdgeS005G011082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G011082P02AtanDown ^ 2) 3 2 q11EdgeS005G011082P02AtanH4 q11EdgeS005G011082P02AtanH3 q11EdgeS005G011082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_8f04a38f44a126ad : q11EdgeS005G011082P02AtanH2 = N3.frac (1215109889810180956352102086084727581602005410521794592379107335769733059493) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G011082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082P02AtanH2_exact : hsum (-q11EdgeS005G011082P02AtanDown ^ 2) 2 4 = q11EdgeS005G011082P02AtanH2 := by
  have hBridge1 : q11EdgeS005G011082P02AtanDown = N3.frac (113945591791) (1099511627776) := by simp only [q11EdgeS005G011082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (113945591791 : Int) * (113945591791 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12983597888601206587681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G011082P02AtanDown * q11EdgeS005G011082P02AtanDown) = N3.frac (12983597888601206587681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082P02AtanDown ^ 2) = (q11EdgeS005G011082P02AtanDown * q11EdgeS005G011082P02AtanDown) := pow_two q11EdgeS005G011082P02AtanDown
  have hBridge8 : (q11EdgeS005G011082P02AtanDown ^ 2) = N3.frac (12983597888601206587681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G011082P02AtanDown ^ 2)) = N3.frac (-12983597888601206587681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12983597888601206587681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G011082P02AtanH2 = N3.frac (1215109889810180956352102086084727581602005410521794592379107335769733059493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8f04a38f44a126ad
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G011082P02AtanH3 = N3.frac (143490674328684914301885537821681762699255373318655) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4cc48e9914749973
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-12983597888601206587681 : Int) * (143490674328684914301885537821681762699255373318655 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1863025216247876809824616386022989973288186002601869119833152345210489055 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G011082P02AtanDown ^ 2)) * q11EdgeS005G011082P02AtanH3) = N3.frac (-1863025216247876809824616386022989973288186002601869119833152345210489055) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1863025216247876809824616386022989973288186002601869119833152345210489055 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1215109889810180956352102086084727581602005410521794592379107335769733059493 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G011082P02AtanDown ^ 2)) * q11EdgeS005G011082P02AtanH3)) = N3.frac (1215109889810180956352102086084727581602005410521794592379107335769733059493) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1215109889810180956352102086084727581602005410521794592379107335769733059493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1215109889810180956352102086084727581602005410521794592379107335769733059493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G011082P02AtanDown ^ 2)) * q11EdgeS005G011082P02AtanH3)) = q11EdgeS005G011082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G011082P02AtanDown ^ 2) 2 3 q11EdgeS005G011082P02AtanH3 q11EdgeS005G011082P02AtanH2 q11EdgeS005G011082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d2436ede8799ca8f : q11EdgeS005G011082P02AtanH1 = N3.frac (2451288528288893234909948882991001052651854217434535198892963550434073928822227785799479167717839547) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G011082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082P02AtanH1_exact : hsum (-q11EdgeS005G011082P02AtanDown ^ 2) 1 5 = q11EdgeS005G011082P02AtanH1 := by
  have hBridge1 : q11EdgeS005G011082P02AtanDown = N3.frac (113945591791) (1099511627776) := by simp only [q11EdgeS005G011082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (113945591791 : Int) * (113945591791 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12983597888601206587681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G011082P02AtanDown * q11EdgeS005G011082P02AtanDown) = N3.frac (12983597888601206587681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082P02AtanDown ^ 2) = (q11EdgeS005G011082P02AtanDown * q11EdgeS005G011082P02AtanDown) := pow_two q11EdgeS005G011082P02AtanDown
  have hBridge8 : (q11EdgeS005G011082P02AtanDown ^ 2) = N3.frac (12983597888601206587681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G011082P02AtanDown ^ 2)) = N3.frac (-12983597888601206587681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12983597888601206587681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G011082P02AtanH1 = N3.frac (2451288528288893234909948882991001052651854217434535198892963550434073928822227785799479167717839547) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d2436ede8799ca8f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G011082P02AtanH2 = N3.frac (1215109889810180956352102086084727581602005410521794592379107335769733059493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8f04a38f44a126ad
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-12983597888601206587681 : Int) * (1215109889810180956352102086084727581602005410521794592379107335769733059493 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-15776498199757910256301187634831639714269505887398750395869506600589854454412049477042042693905733 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G011082P02AtanDown ^ 2)) * q11EdgeS005G011082P02AtanH2) = N3.frac (-15776498199757910256301187634831639714269505887398750395869506600589854454412049477042042693905733) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-15776498199757910256301187634831639714269505887398750395869506600589854454412049477042042693905733 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2451288528288893234909948882991001052651854217434535198892963550434073928822227785799479167717839547 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G011082P02AtanDown ^ 2)) * q11EdgeS005G011082P02AtanH2)) = N3.frac (2451288528288893234909948882991001052651854217434535198892963550434073928822227785799479167717839547) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2451288528288893234909948882991001052651854217434535198892963550434073928822227785799479167717839547 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2451288528288893234909948882991001052651854217434535198892963550434073928822227785799479167717839547 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G011082P02AtanDown ^ 2)) * q11EdgeS005G011082P02AtanH2)) = q11EdgeS005G011082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G011082P02AtanDown ^ 2) 1 4 q11EdgeS005G011082P02AtanH2 q11EdgeS005G011082P02AtanH1 q11EdgeS005G011082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_bb194663731be3f6 : q11EdgeS005G011082P02AtanH0 = N3.frac (8915669283010894229887611484863513888248953023652597447681485043396936463277944620251461618159831237544121725943288719727333) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G011082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082P02AtanH0_exact : hsum (-q11EdgeS005G011082P02AtanDown ^ 2) 0 6 = q11EdgeS005G011082P02AtanH0 := by
  have hBridge1 : q11EdgeS005G011082P02AtanDown = N3.frac (113945591791) (1099511627776) := by simp only [q11EdgeS005G011082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (113945591791 : Int) * (113945591791 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12983597888601206587681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G011082P02AtanDown * q11EdgeS005G011082P02AtanDown) = N3.frac (12983597888601206587681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082P02AtanDown ^ 2) = (q11EdgeS005G011082P02AtanDown * q11EdgeS005G011082P02AtanDown) := pow_two q11EdgeS005G011082P02AtanDown
  have hBridge8 : (q11EdgeS005G011082P02AtanDown ^ 2) = N3.frac (12983597888601206587681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G011082P02AtanDown ^ 2)) = N3.frac (-12983597888601206587681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12983597888601206587681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G011082P02AtanH0 = N3.frac (8915669283010894229887611484863513888248953023652597447681485043396936463277944620251461618159831237544121725943288719727333) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_bb194663731be3f6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G011082P02AtanH1 = N3.frac (2451288528288893234909948882991001052651854217434535198892963550434073928822227785799479167717839547) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d2436ede8799ca8f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-12983597888601206587681 : Int) * (2451288528288893234909948882991001052651854217434535198892963550434073928822227785799479167717839547 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-31826544560244033270148446126922256303477548500662024276749627016407547010410119140259530955846348381282764942281344820507 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G011082P02AtanDown ^ 2)) * q11EdgeS005G011082P02AtanH1) = N3.frac (-31826544560244033270148446126922256303477548500662024276749627016407547010410119140259530955846348381282764942281344820507) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-31826544560244033270148446126922256303477548500662024276749627016407547010410119140259530955846348381282764942281344820507 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8915669283010894229887611484863513888248953023652597447681485043396936463277944620251461618159831237544121725943288719727333 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G011082P02AtanDown ^ 2)) * q11EdgeS005G011082P02AtanH1)) = N3.frac (8915669283010894229887611484863513888248953023652597447681485043396936463277944620251461618159831237544121725943288719727333) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8915669283010894229887611484863513888248953023652597447681485043396936463277944620251461618159831237544121725943288719727333 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8915669283010894229887611484863513888248953023652597447681485043396936463277944620251461618159831237544121725943288719727333 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G011082P02AtanDown ^ 2)) * q11EdgeS005G011082P02AtanH1)) = q11EdgeS005G011082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G011082P02AtanDown ^ 2) 0 5 q11EdgeS005G011082P02AtanH1 q11EdgeS005G011082P02AtanH0 q11EdgeS005G011082P02AtanH1_exact hBridge33
theorem q11EdgeS005G011082P02AtanP0_exact : (q11EdgeS005G011082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G011082P02AtanP0 := by
  have hBridge1 : q11EdgeS005G011082P02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G011082P02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G011082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_bee943300964a767 : q11EdgeS005G011082P02AtanP1 = N3.frac (12983597888601206587681) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G011082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082P02AtanP1_exact : (q11EdgeS005G011082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G011082P02AtanP1 := by
  have hBridge1 : q11EdgeS005G011082P02AtanP1 = N3.frac (12983597888601206587681) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_bee943300964a767
  have hBridge2 : q11EdgeS005G011082P02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G011082P02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G011082P02AtanDown = N3.frac (113945591791) (1099511627776) := by simp only [q11EdgeS005G011082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (113945591791 : Int) * (113945591791 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12983597888601206587681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G011082P02AtanDown * q11EdgeS005G011082P02AtanDown) = N3.frac (12983597888601206587681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082P02AtanDown ^ 2) = (q11EdgeS005G011082P02AtanDown * q11EdgeS005G011082P02AtanDown) := pow_two q11EdgeS005G011082P02AtanDown
  have hBridge10 : (q11EdgeS005G011082P02AtanDown ^ 2) = N3.frac (12983597888601206587681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (12983597888601206587681 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12983597888601206587681 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G011082P02AtanP0 * (q11EdgeS005G011082P02AtanDown ^ 2)) = N3.frac (12983597888601206587681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12983597888601206587681 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (12983597888601206587681 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G011082P02AtanP0 * (q11EdgeS005G011082P02AtanDown ^ 2)) = q11EdgeS005G011082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082P02AtanDown ^ 2) 0 q11EdgeS005G011082P02AtanP0 q11EdgeS005G011082P02AtanP1 q11EdgeS005G011082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_09d3d7604a4f65fc : q11EdgeS005G011082P02AtanP2 = N3.frac (168573814132889709708494886196527031940957761) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G011082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082P02AtanP2_exact : (q11EdgeS005G011082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G011082P02AtanP2 := by
  have hBridge1 : q11EdgeS005G011082P02AtanP2 = N3.frac (168573814132889709708494886196527031940957761) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_09d3d7604a4f65fc
  have hBridge2 : q11EdgeS005G011082P02AtanP1 = N3.frac (12983597888601206587681) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_bee943300964a767
  have hBridge3 : q11EdgeS005G011082P02AtanDown = N3.frac (113945591791) (1099511627776) := by simp only [q11EdgeS005G011082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (113945591791 : Int) * (113945591791 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12983597888601206587681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G011082P02AtanDown * q11EdgeS005G011082P02AtanDown) = N3.frac (12983597888601206587681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082P02AtanDown ^ 2) = (q11EdgeS005G011082P02AtanDown * q11EdgeS005G011082P02AtanDown) := pow_two q11EdgeS005G011082P02AtanDown
  have hBridge10 : (q11EdgeS005G011082P02AtanDown ^ 2) = N3.frac (12983597888601206587681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12983597888601206587681 : Int) * (12983597888601206587681 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (168573814132889709708494886196527031940957761 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G011082P02AtanP1 * (q11EdgeS005G011082P02AtanDown ^ 2)) = N3.frac (168573814132889709708494886196527031940957761) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (168573814132889709708494886196527031940957761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (168573814132889709708494886196527031940957761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G011082P02AtanP1 * (q11EdgeS005G011082P02AtanDown ^ 2)) = q11EdgeS005G011082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082P02AtanDown ^ 2) 1 q11EdgeS005G011082P02AtanP1 q11EdgeS005G011082P02AtanP2 q11EdgeS005G011082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_110d337e240e9c0a : q11EdgeS005G011082P02AtanP3 = N3.frac (2188694617249239073875353054325791592592180172043106877753763942241) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G011082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082P02AtanP3_exact : (q11EdgeS005G011082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G011082P02AtanP3 := by
  have hBridge1 : q11EdgeS005G011082P02AtanP3 = N3.frac (2188694617249239073875353054325791592592180172043106877753763942241) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_110d337e240e9c0a
  have hBridge2 : q11EdgeS005G011082P02AtanP2 = N3.frac (168573814132889709708494886196527031940957761) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_09d3d7604a4f65fc
  have hBridge3 : q11EdgeS005G011082P02AtanDown = N3.frac (113945591791) (1099511627776) := by simp only [q11EdgeS005G011082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (113945591791 : Int) * (113945591791 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12983597888601206587681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G011082P02AtanDown * q11EdgeS005G011082P02AtanDown) = N3.frac (12983597888601206587681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082P02AtanDown ^ 2) = (q11EdgeS005G011082P02AtanDown * q11EdgeS005G011082P02AtanDown) := pow_two q11EdgeS005G011082P02AtanDown
  have hBridge10 : (q11EdgeS005G011082P02AtanDown ^ 2) = N3.frac (12983597888601206587681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (168573814132889709708494886196527031940957761 : Int) * (12983597888601206587681 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2188694617249239073875353054325791592592180172043106877753763942241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G011082P02AtanP2 * (q11EdgeS005G011082P02AtanDown ^ 2)) = N3.frac (2188694617249239073875353054325791592592180172043106877753763942241) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2188694617249239073875353054325791592592180172043106877753763942241 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2188694617249239073875353054325791592592180172043106877753763942241 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G011082P02AtanP2 * (q11EdgeS005G011082P02AtanDown ^ 2)) = q11EdgeS005G011082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082P02AtanDown ^ 2) 2 q11EdgeS005G011082P02AtanP2 q11EdgeS005G011082P02AtanP3 q11EdgeS005G011082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_6cfa2f074263673a : q11EdgeS005G011082P02AtanP4 = N3.frac (28417130811310046431487297277697070668028337106505862301640427504542724016876689986133121) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G011082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082P02AtanP4_exact : (q11EdgeS005G011082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G011082P02AtanP4 := by
  have hBridge1 : q11EdgeS005G011082P02AtanP4 = N3.frac (28417130811310046431487297277697070668028337106505862301640427504542724016876689986133121) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6cfa2f074263673a
  have hBridge2 : q11EdgeS005G011082P02AtanP3 = N3.frac (2188694617249239073875353054325791592592180172043106877753763942241) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_110d337e240e9c0a
  have hBridge3 : q11EdgeS005G011082P02AtanDown = N3.frac (113945591791) (1099511627776) := by simp only [q11EdgeS005G011082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (113945591791 : Int) * (113945591791 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12983597888601206587681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G011082P02AtanDown * q11EdgeS005G011082P02AtanDown) = N3.frac (12983597888601206587681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082P02AtanDown ^ 2) = (q11EdgeS005G011082P02AtanDown * q11EdgeS005G011082P02AtanDown) := pow_two q11EdgeS005G011082P02AtanDown
  have hBridge10 : (q11EdgeS005G011082P02AtanDown ^ 2) = N3.frac (12983597888601206587681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2188694617249239073875353054325791592592180172043106877753763942241 : Int) * (12983597888601206587681 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (28417130811310046431487297277697070668028337106505862301640427504542724016876689986133121 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G011082P02AtanP3 * (q11EdgeS005G011082P02AtanDown ^ 2)) = N3.frac (28417130811310046431487297277697070668028337106505862301640427504542724016876689986133121) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (28417130811310046431487297277697070668028337106505862301640427504542724016876689986133121 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (28417130811310046431487297277697070668028337106505862301640427504542724016876689986133121 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G011082P02AtanP3 * (q11EdgeS005G011082P02AtanDown ^ 2)) = q11EdgeS005G011082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082P02AtanDown ^ 2) 3 q11EdgeS005G011082P02AtanP3 q11EdgeS005G011082P02AtanP4 q11EdgeS005G011082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_0e3ffb6114a4adf7 : q11EdgeS005G011082P02AtanP5 = N3.frac (368956599601829411607792729729923985179220963302516376535212616022789720099931257692851699344361644884624682401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G011082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082P02AtanP5_exact : (q11EdgeS005G011082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G011082P02AtanP5 := by
  have hBridge1 : q11EdgeS005G011082P02AtanP5 = N3.frac (368956599601829411607792729729923985179220963302516376535212616022789720099931257692851699344361644884624682401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0e3ffb6114a4adf7
  have hBridge2 : q11EdgeS005G011082P02AtanP4 = N3.frac (28417130811310046431487297277697070668028337106505862301640427504542724016876689986133121) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6cfa2f074263673a
  have hBridge3 : q11EdgeS005G011082P02AtanDown = N3.frac (113945591791) (1099511627776) := by simp only [q11EdgeS005G011082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (113945591791 : Int) * (113945591791 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12983597888601206587681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G011082P02AtanDown * q11EdgeS005G011082P02AtanDown) = N3.frac (12983597888601206587681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082P02AtanDown ^ 2) = (q11EdgeS005G011082P02AtanDown * q11EdgeS005G011082P02AtanDown) := pow_two q11EdgeS005G011082P02AtanDown
  have hBridge10 : (q11EdgeS005G011082P02AtanDown ^ 2) = N3.frac (12983597888601206587681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (28417130811310046431487297277697070668028337106505862301640427504542724016876689986133121 : Int) * (12983597888601206587681 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (368956599601829411607792729729923985179220963302516376535212616022789720099931257692851699344361644884624682401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G011082P02AtanP4 * (q11EdgeS005G011082P02AtanDown ^ 2)) = N3.frac (368956599601829411607792729729923985179220963302516376535212616022789720099931257692851699344361644884624682401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (368956599601829411607792729729923985179220963302516376535212616022789720099931257692851699344361644884624682401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (368956599601829411607792729729923985179220963302516376535212616022789720099931257692851699344361644884624682401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G011082P02AtanP4 * (q11EdgeS005G011082P02AtanDown ^ 2)) = q11EdgeS005G011082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082P02AtanDown ^ 2) 4 q11EdgeS005G011082P02AtanP4 q11EdgeS005G011082P02AtanP5 q11EdgeS005G011082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_9d2bb5bf5da21424 : q11EdgeS005G011082P02AtanP6 = N3.frac (4790384127575793127736221233900980943322724480464993384041006874281803284376461339677577846064854888181024839562595863336693584102081) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G011082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082P02AtanP6_exact : (q11EdgeS005G011082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G011082P02AtanP6 := by
  have hBridge1 : q11EdgeS005G011082P02AtanP6 = N3.frac (4790384127575793127736221233900980943322724480464993384041006874281803284376461339677577846064854888181024839562595863336693584102081) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_9d2bb5bf5da21424
  have hBridge2 : q11EdgeS005G011082P02AtanP5 = N3.frac (368956599601829411607792729729923985179220963302516376535212616022789720099931257692851699344361644884624682401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0e3ffb6114a4adf7
  have hBridge3 : q11EdgeS005G011082P02AtanDown = N3.frac (113945591791) (1099511627776) := by simp only [q11EdgeS005G011082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (113945591791 : Int) * (113945591791 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12983597888601206587681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G011082P02AtanDown * q11EdgeS005G011082P02AtanDown) = N3.frac (12983597888601206587681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082P02AtanDown ^ 2) = (q11EdgeS005G011082P02AtanDown * q11EdgeS005G011082P02AtanDown) := pow_two q11EdgeS005G011082P02AtanDown
  have hBridge10 : (q11EdgeS005G011082P02AtanDown ^ 2) = N3.frac (12983597888601206587681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (368956599601829411607792729729923985179220963302516376535212616022789720099931257692851699344361644884624682401 : Int) * (12983597888601206587681 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (4790384127575793127736221233900980943322724480464993384041006874281803284376461339677577846064854888181024839562595863336693584102081 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G011082P02AtanP5 * (q11EdgeS005G011082P02AtanDown ^ 2)) = N3.frac (4790384127575793127736221233900980943322724480464993384041006874281803284376461339677577846064854888181024839562595863336693584102081) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4790384127575793127736221233900980943322724480464993384041006874281803284376461339677577846064854888181024839562595863336693584102081 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (4790384127575793127736221233900980943322724480464993384041006874281803284376461339677577846064854888181024839562595863336693584102081 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G011082P02AtanP5 * (q11EdgeS005G011082P02AtanDown ^ 2)) = q11EdgeS005G011082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082P02AtanDown ^ 2) 5 q11EdgeS005G011082P02AtanP5 q11EdgeS005G011082P02AtanP6 q11EdgeS005G011082P02AtanP5_exact hBridge19
def q11EdgeS005G011082P02AtanSeries : QI := ⟨((15965939680197134607844108139357114771040879694709049526852198726731273281572356747684660236670228085263908043258472740230444639682913608246635015542019071929049 : Rat) / (45045 * 2 ^ 520)), ((15965939680341536464352549269761411253728488497161715616595359787183447931003361284408249177856382634014650122865613403570492558560825014315665965384515259208999 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G011082P02AtanShifted : QI := ⟨((5134838107442042383915299749398481910564323773093656404666470917643533690380495839710512334437382944387591954443621783940287405926270252283741598953010278643486856623090784649 : Rat) / (4295825958251953125 * 2 ^ 520)), ((5134838107455813618124137825132132098752778260317022898579650579732607810100685710854101519568675474983238123974560493558760480956076452437026922076173828400537122612811441783 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G011082P02AtanPositive : QI := ⟨((5134838107442042383915299749398481910564323773093656404666470917643533690380495839710512334437382944387591954443621783940287405926270252283741598953010278643486856623090784649 : Rat) / (4295825958251953125 * 2 ^ 520)), ((5134838107455813618124137825132132098752778260317022898579650579732607810100685710854101519568675474983238123974560493558760480956076452437026922076173828400537122612811441783 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G011082P02AtanValue : QI := ⟨((382897172141 : Rat) / 1099511627776), ((382897172143 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_6700312ff3177faa : q11EdgeS005G011082P02AtanSeries.lo = N3.frac (15965939680197134607844108139357114771040879694709049526852198726731273281572356747684660236670228085263908043258472740230444639682913608246635015542019071929049) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G011082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_75b6e6f736834e6c : q11EdgeS005G011082P02AtanSeries.hi = N3.frac (15965939680341536464352549269761411253728488497161715616595359787183447931003361284408249177856382634014650122865613403570492558560825014315665965384515259208999) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G011082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082P02AtanSeries_exact : atser q11EdgeS005G011082P02AtanRatio = q11EdgeS005G011082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G011082P02AtanRatio q11EdgeS005G011082P02AtanDown q11EdgeS005G011082P02AtanUp q11EdgeS005G011082P02AtanH0 q11EdgeS005G011082P02AtanP6 q11EdgeS005G011082P02AtanSeries
    q11EdgeS005G011082P02AtanDown_exact q11EdgeS005G011082P02AtanUp_exact q11EdgeS005G011082P02AtanH0_exact q11EdgeS005G011082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G011082P02AtanDown = N3.frac (113945591791) (1099511627776) := by simp only [q11EdgeS005G011082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G011082P02AtanUp = N3.frac (7121599487) (68719476736) := by simp only [q11EdgeS005G011082P02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G011082P02AtanH0 = N3.frac (8915669283010894229887611484863513888248953023652597447681485043396936463277944620251461618159831237544121725943288719727333) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_bb194663731be3f6
  have hBridge7 : q11EdgeS005G011082P02AtanP6 = N3.frac (4790384127575793127736221233900980943322724480464993384041006874281803284376461339677577846064854888181024839562595863336693584102081) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_9d2bb5bf5da21424
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (113945591791 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G011082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (113945591791 : Int) * (8915669283010894229887611484863513888248953023652597447681485043396936463277944620251461618159831237544121725943288719727333 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (1015901212665517005324651090062261328860274393016254036570362974143579242224631939472677557313944442786652847535948350874105694843123403 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G011082P02AtanDown * q11EdgeS005G011082P02AtanH0) = N3.frac (1015901212665517005324651090062261328860274393016254036570362974143579242224631939472677557313944442786652847535948350874105694843123403) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (113945591791 : Int) * (4790384127575793127736221233900980943322724480464993384041006874281803284376461339677577846064854888181024839562595863336693584102081 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (545843154322836990146094584642947505082321270825026690003452263301539213340923351779994276803330990800326006880830815236068110325744448899617071 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G011082P02AtanDown * q11EdgeS005G011082P02AtanP6) = N3.frac (545843154322836990146094584642947505082321270825026690003452263301539213340923351779994276803330990800326006880830815236068110325744448899617071) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (545843154322836990146094584642947505082321270825026690003452263301539213340923351779994276803330990800326006880830815236068110325744448899617071 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (545843154322836990146094584642947505082321270825026690003452263301539213340923351779994276803330990800326006880830815236068110325744448899617071 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G011082P02AtanDown * q11EdgeS005G011082P02AtanP6) / (13 : Rat)) = N3.frac (545843154322836990146094584642947505082321270825026690003452263301539213340923351779994276803330990800326006880830815236068110325744448899617071) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((1015901212665517005324651090062261328860274393016254036570362974143579242224631939472677557313944442786652847535948350874105694843123403 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (545843154322836990146094584642947505082321270825026690003452263301539213340923351779994276803330990800326006880830815236068110325744448899617071 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (15965939680197134607844108139357114771040879694709049526852198726731273281572356747684660236670228085263908043258472740230444639682913608246635015542019071929049 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G011082P02AtanDown * q11EdgeS005G011082P02AtanH0) - ((q11EdgeS005G011082P02AtanDown * q11EdgeS005G011082P02AtanP6) / (13 : Rat))) = N3.frac (15965939680197134607844108139357114771040879694709049526852198726731273281572356747684660236670228085263908043258472740230444639682913608246635015542019071929049) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((1015901212665517005324651090062261328860274393016254036570362974143579242224631939472677557313944442786652847535948350874105694843123403 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (545843154322836990146094584642947505082321270825026690003452263301539213340923351779994276803330990800326006880830815236068110325744448899617071 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (15965939680200917300903565399698827206512455320919270013259016161692997205757036414433112835498063445602155127024718999458128797232499560251192424572893418231079 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G011082P02AtanDown * q11EdgeS005G011082P02AtanH0) + ((q11EdgeS005G011082P02AtanDown * q11EdgeS005G011082P02AtanP6) / (13 : Rat))) = N3.frac (15965939680200917300903565399698827206512455320919270013259016161692997205757036414433112835498063445602155127024718999458128797232499560251192424572893418231079) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((7121599487 : Int) * 1099511627776 - (113945591791 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G011082P02AtanUp - q11EdgeS005G011082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((15965939680200917300903565399698827206512455320919270013259016161692997205757036414433112835498063445602155127024718999458128797232499560251192424572893418231079 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (15965939680341536464352549269761411253728488497161715616595359787183447931003361284408249177856382634014650122865613403570492558560825014315665965384515259208999 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G011082P02AtanDown * q11EdgeS005G011082P02AtanH0) + ((q11EdgeS005G011082P02AtanDown * q11EdgeS005G011082P02AtanP6) / (13 : Rat))) + (q11EdgeS005G011082P02AtanUp - q11EdgeS005G011082P02AtanDown)) = N3.frac (15965939680341536464352549269761411253728488497161715616595359787183447931003361284408249177856382634014650122865613403570492558560825014315665965384515259208999) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G011082P02AtanSeries.lo = N3.frac (15965939680197134607844108139357114771040879694709049526852198726731273281572356747684660236670228085263908043258472740230444639682913608246635015542019071929049) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6700312ff3177faa
  have hBridge52 : q11EdgeS005G011082P02AtanSeries.hi = N3.frac (15965939680341536464352549269761411253728488497161715616595359787183447931003361284408249177856382634014650122865613403570492558560825014315665965384515259208999) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_75b6e6f736834e6c
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (15965939680197134607844108139357114771040879694709049526852198726731273281572356747684660236670228085263908043258472740230444639682913608246635015542019071929049 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (15965939680197134607844108139357114771040879694709049526852198726731273281572356747684660236670228085263908043258472740230444639682913608246635015542019071929049 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G011082P02AtanDown * q11EdgeS005G011082P02AtanH0) - ((q11EdgeS005G011082P02AtanDown * q11EdgeS005G011082P02AtanP6) / (13 : Rat))) = q11EdgeS005G011082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (15965939680341536464352549269761411253728488497161715616595359787183447931003361284408249177856382634014650122865613403570492558560825014315665965384515259208999 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (15965939680341536464352549269761411253728488497161715616595359787183447931003361284408249177856382634014650122865613403570492558560825014315665965384515259208999 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G011082P02AtanDown * q11EdgeS005G011082P02AtanH0) + ((q11EdgeS005G011082P02AtanDown * q11EdgeS005G011082P02AtanP6) / (13 : Rat))) + (q11EdgeS005G011082P02AtanUp - q11EdgeS005G011082P02AtanDown)) = q11EdgeS005G011082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_a0c6896e38f42bec : q11EdgeS005G011082P02AtanShifted.lo = N3.frac (5134838107442042383915299749398481910564323773093656404666470917643533690380495839710512334437382944387591954443621783940287405926270252283741598953010278643486856623090784649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G011082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_162e05c1744c0ba6 : q11EdgeS005G011082P02AtanShifted.hi = N3.frac (5134838107455813618124137825132132098752778260317022898579650579732607810100685710854101519568675474983238123974560493558760480956076452437026922076173828400537122612811441783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G011082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082P02AtanShifted_exact : atanS q11EdgeS005G011082P02AtanReduced = q11EdgeS005G011082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G011082P02AtanReduced q11EdgeS005G011082P02AtanRatio q11EdgeS005G011082P02AtanIndex q11EdgeS005G011082P02AtanSeries q11EdgeS005G011082P02AtanShifted
    q11EdgeS005G011082P02AtanIndex_exact q11EdgeS005G011082P02AtanRatio_exact q11EdgeS005G011082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G011082P02AtanSeries.lo = N3.frac (15965939680197134607844108139357114771040879694709049526852198726731273281572356747684660236670228085263908043258472740230444639682913608246635015542019071929049) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6700312ff3177faa
  have hBridge9 : q11EdgeS005G011082P02AtanSeries.hi = N3.frac (15965939680341536464352549269761411253728488497161715616595359787183447931003361284408249177856382634014650122865613403570492558560825014315665965384515259208999) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_75b6e6f736834e6c
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (15965939680197134607844108139357114771040879694709049526852198726731273281572356747684660236670228085263908043258472740230444639682913608246635015542019071929049 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (5134838107442042383915299749398481910564323773093656404666470917643533690380495839710512334437382944387591954443621783940287405926270252283741598953010278643486856623090784649 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G011082P02AtanSeries.lo) = N3.frac (5134838107442042383915299749398481910564323773093656404666470917643533690380495839710512334437382944387591954443621783940287405926270252283741598953010278643486856623090784649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (15965939680341536464352549269761411253728488497161715616595359787183447931003361284408249177856382634014650122865613403570492558560825014315665965384515259208999 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (5134838107455813618124137825132132098752778260317022898579650579732607810100685710854101519568675474983238123974560493558760480956076452437026922076173828400537122612811441783 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G011082P02AtanSeries.hi) = N3.frac (5134838107455813618124137825132132098752778260317022898579650579732607810100685710854101519568675474983238123974560493558760480956076452437026922076173828400537122612811441783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G011082P02AtanShifted.lo = N3.frac (5134838107442042383915299749398481910564323773093656404666470917643533690380495839710512334437382944387591954443621783940287405926270252283741598953010278643486856623090784649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a0c6896e38f42bec
  have hBridge21 : q11EdgeS005G011082P02AtanShifted.hi = N3.frac (5134838107455813618124137825132132098752778260317022898579650579732607810100685710854101519568675474983238123974560493558760480956076452437026922076173828400537122612811441783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_162e05c1744c0ba6
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (5134838107442042383915299749398481910564323773093656404666470917643533690380495839710512334437382944387591954443621783940287405926270252283741598953010278643486856623090784649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (5134838107442042383915299749398481910564323773093656404666470917643533690380495839710512334437382944387591954443621783940287405926270252283741598953010278643486856623090784649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G011082P02AtanSeries.lo) = q11EdgeS005G011082P02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (5134838107455813618124137825132132098752778260317022898579650579732607810100685710854101519568675474983238123974560493558760480956076452437026922076173828400537122612811441783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (5134838107455813618124137825132132098752778260317022898579650579732607810100685710854101519568675474983238123974560493558760480956076452437026922076173828400537122612811441783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G011082P02AtanSeries.hi) = q11EdgeS005G011082P02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G011082P02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_3363d41a8aa419fc : q11EdgeS005G011082P02AtanPositive.lo = N3.frac (5134838107442042383915299749398481910564323773093656404666470917643533690380495839710512334437382944387591954443621783940287405926270252283741598953010278643486856623090784649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G011082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fc325f84237f0717 : q11EdgeS005G011082P02AtanPositive.hi = N3.frac (5134838107455813618124137825132132098752778260317022898579650579732607810100685710854101519568675474983238123974560493558760480956076452437026922076173828400537122612811441783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G011082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082P02AtanPositive_exact : atanP q11EdgeS005G011082P02AtanMagnitude = q11EdgeS005G011082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G011082P02AtanMagnitude q11EdgeS005G011082P02AtanReduced q11EdgeS005G011082P02AtanShifted q11EdgeS005G011082P02AtanPositive
    q11EdgeS005G011082P02AtanReduced_exact q11EdgeS005G011082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G011082P02AtanMagnitude = N3.frac (308760999815911627349) (850490831612500000000) := by simp only [q11EdgeS005G011082P02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (850490831612500000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (308760999815911627349 : Int) * 1 ≤ (1 : Int) * 850490831612500000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G011082P02AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G011082P02AtanShifted.lo = N3.frac (5134838107442042383915299749398481910564323773093656404666470917643533690380495839710512334437382944387591954443621783940287405926270252283741598953010278643486856623090784649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a0c6896e38f42bec
  have hBridge10 : q11EdgeS005G011082P02AtanShifted.hi = N3.frac (5134838107455813618124137825132132098752778260317022898579650579732607810100685710854101519568675474983238123974560493558760480956076452437026922076173828400537122612811441783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_162e05c1744c0ba6
  have hBridge11 : q11EdgeS005G011082P02AtanPositive.lo = N3.frac (5134838107442042383915299749398481910564323773093656404666470917643533690380495839710512334437382944387591954443621783940287405926270252283741598953010278643486856623090784649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3363d41a8aa419fc
  have hBridge12 : q11EdgeS005G011082P02AtanPositive.hi = N3.frac (5134838107455813618124137825132132098752778260317022898579650579732607810100685710854101519568675474983238123974560493558760480956076452437026922076173828400537122612811441783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fc325f84237f0717
  have hInt13 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (5134838107442042383915299749398481910564323773093656404666470917643533690380495839710512334437382944387591954443621783940287405926270252283741598953010278643486856623090784649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (5134838107442042383915299749398481910564323773093656404666470917643533690380495839710512334437382944387591954443621783940287405926270252283741598953010278643486856623090784649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G011082P02AtanShifted.lo = q11EdgeS005G011082P02AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt19 : (5134838107455813618124137825132132098752778260317022898579650579732607810100685710854101519568675474983238123974560493558760480956076452437026922076173828400537122612811441783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (5134838107455813618124137825132132098752778260317022898579650579732607810100685710854101519568675474983238123974560493558760480956076452437026922076173828400537122612811441783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G011082P02AtanShifted.hi = q11EdgeS005G011082P02AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G011082P02AtanValue_exact : atanI q11EdgeS005G011082P02AtanArgument = q11EdgeS005G011082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G011082P02AtanArgument q11EdgeS005G011082P02AtanMagnitude q11EdgeS005G011082P02AtanPositive q11EdgeS005G011082P02AtanValue
    q11EdgeS005G011082P02AtanMagnitude_exact q11EdgeS005G011082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G011082P02AtanArgument = N3.frac (308760999815911627349) (850490831612500000000) := by simp only [q11EdgeS005G011082P02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (850490831612500000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 850490831612500000000 ≤ (308760999815911627349 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G011082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G011082P02AtanPositive.lo = N3.frac (5134838107442042383915299749398481910564323773093656404666470917643533690380495839710512334437382944387591954443621783940287405926270252283741598953010278643486856623090784649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3363d41a8aa419fc
  have hBridge10 : q11EdgeS005G011082P02AtanPositive.hi = N3.frac (5134838107455813618124137825132132098752778260317022898579650579732607810100685710854101519568675474983238123974560493558760480956076452437026922076173828400537122612811441783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fc325f84237f0717
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (382897172141 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (5134838107442042383915299749398481910564323773093656404666470917643533690380495839710512334437382944387591954443621783940287405926270252283741598953010278643486856623090784649 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4454160078269121046217886756847266347086720883789365832005605158023655460380305202623141133640009086285762205071480231688571914751512183523774484920007834116075137647062810624 rfl
  have hInt13 : (5134838107442042383915299749398481910564323773093656404666470917643533690380495839710512334437382944387591954443621783940287405926270252283741598953010278643486856623090784649 : Int) * 1099511627776 < ((382897172141 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 10290827914999050007256526232512654034073143212611619512221880809565379225524551329848548997242026189600406863581114108172447217359428569484943867606336357883924862352937189375 rfl
  have hBridge14 : (rdn q11EdgeS005G011082P02AtanPositive.lo) = N3.frac (382897172141) 1099511627776 := root129_rdn_cert (382897172141 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((382897172143 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (5134838107455813618124137825132132098752778260317022898579650579732607810100685710854101519568675474983238123974560493558760480956076452437026922076173828400537122612811441783 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4850804226445038168256757600743667862581945012486546771273641268694887647350884240888317592807176529901268142315204537477947630996577771834742856438370932727606546583789764607 rfl
  have hInt17 : (5134838107455813618124137825132132098752778260317022898579650579732607810100685710854101519568675474983238123974560493558760480956076452437026922076173828400537122612811441783 : Int) * 1099511627776 ≤ (382897172143 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 9894183766823132885217655388616252518577919083914438572953844698894147038553972291583372538074858745984900926337389802383071501114362981173975496087973259272393453416210235392 rfl
  have hBridge18 : (rup q11EdgeS005G011082P02AtanPositive.hi) = N3.frac (382897172143) 1099511627776 := root129_rup_cert (382897172143 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G011082P02AtanValue.lo = N3.frac (382897172141) (1099511627776) := by simp only [q11EdgeS005G011082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G011082P02AtanValue.hi = N3.frac (382897172143) (1099511627776) := by simp only [q11EdgeS005G011082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (382897172141 : Int) * 1099511627776 = (382897172141 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G011082P02AtanPositive.lo) = q11EdgeS005G011082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (382897172143 : Int) * 1099511627776 = (382897172143 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G011082P02AtanPositive.hi) = q11EdgeS005G011082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G011082P02 : EV := ⟨⟨((31909598887 : Rat) / 549755813888), ((63819197829 : Rat) / 1099511627776)⟩, ⟨((200634657683 : Rat) / 1099511627776), ((100317328905 : Rat) / 549755813888)⟩, ⟨((382897172141 : Rat) / 1099511627776), ((382897172143 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G011082P02AtU_exact : edge q11EdgeS005G011082P02U q11EdgeS005G011082Y = q11EdgeS005G011082P02 := by
  refine q11Edge082_exact q11EdgeS005G011082P02U q11EdgeS005G011082Y q11EdgeS005G011082P02LogArgument q11EdgeS005G011082P02AtanArgument q11EdgeS005G011082P02LogValue q11EdgeS005G011082P02AtanValue q11EdgeS005G011082P02
    q11EdgeS005G011082P02LogArgument_exact q11EdgeS005G011082P02AtanArgument_exact q11EdgeS005G011082P02LogValue_exact q11EdgeS005G011082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G011082P02U = N3.frac (308760999815911627349) (753885727751597005000) := by simp only [q11EdgeS005G011082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 753885727751597005000 ≤ (308760999815911627349 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G011082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (150777145550319401 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 150777145550319401 ≤ (170098166322500000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G011082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G011082P02LogValue.lo = N3.frac (200634657683) (549755813888) := by simp only [q11EdgeS005G011082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G011082P02LogValue.hi = N3.frac (100317328905) (274877906944) := by simp only [q11EdgeS005G011082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (200634657683 : Int) * (1099511627776 : Int) = (200634657683 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082P02LogValue.lo) = N3.frac (200634657683) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (100317328905 : Int) * (549755813888 : Int) = (100317328905 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082P02LogValue.hi) = N3.frac (100317328905) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G011082P02AtanValue.lo = N3.frac (382897172141) (1099511627776) := by simp only [q11EdgeS005G011082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G011082P02AtanValue.hi = N3.frac (382897172143) (1099511627776) := by simp only [q11EdgeS005G011082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((200634657683 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-898876970093 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082P02LogValue.lo) - (1 : Rat)) = N3.frac (-898876970093) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (753885727751597005000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (828906123677252799551116410880000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (308760999815911627349 : Int) * (-898876970093 : Int) * (828906123677252799551116410880000 : Int) = (-277538151997411974362118033873457 : Int) * 753885727751597005000 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G011082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082P02LogValue.lo) - (1 : Rat))) = N3.frac (-277538151997411974362118033873457) (828906123677252799551116410880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (150777145550319401 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (5180663272982829997194477568 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (170098166322500000 : Int) * (382897172141 : Int) * (5180663272982829997194477568 : Int) = (2035315839726710356921015625 : Int) * 150777145550319401 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G011082Y * q11EdgeS005G011082P02AtanValue.lo) = N3.frac (2035315839726710356921015625) (5180663272982829997194477568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (828906123677252799551116410880000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (5180663272982829997194477568 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (828906123677252799551116410880000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-277538151997411974362118033873457 : Int) * 5180663272982829997194477568 + (2035315839726710356921015625 : Int) * 828906123677252799551116410880000) * (828906123677252799551116410880000 : Int) = (48112382358861682745244466126543 : Int) * 828906123677252799551116410880000 * 5180663272982829997194477568 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G011082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G011082Y * q11EdgeS005G011082P02AtanValue.lo)) = N3.frac (48112382358861682745244466126543) (828906123677252799551116410880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((100317328905 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-449438484983 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082P02LogValue.hi) - (1 : Rat)) = N3.frac (-449438484983) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (753885727751597005000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (414453061838626399775558205440000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (308760999815911627349 : Int) * (-449438484983 : Int) * (414453061838626399775558205440000 : Int) = (-138769075979099663692748628600067 : Int) * 753885727751597005000 * 549755813888 := by decide +kernel
  have hBridge67 : (q11EdgeS005G011082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082P02LogValue.hi) - (1 : Rat))) = N3.frac (-138769075979099663692748628600067) (414453061838626399775558205440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (150777145550319401 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (5180663272982829997194477568 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (170098166322500000 : Int) * (382897172143 : Int) * (5180663272982829997194477568 : Int) = (2035315839737341492316171875 : Int) * 150777145550319401 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G011082Y * q11EdgeS005G011082P02AtanValue.hi) = N3.frac (2035315839737341492316171875) (5180663272982829997194477568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (414453061838626399775558205440000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (5180663272982829997194477568 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (414453061838626399775558205440000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-138769075979099663692748628600067 : Int) * 5180663272982829997194477568 + (2035315839737341492316171875 : Int) * 414453061838626399775558205440000) * (414453061838626399775558205440000 : Int) = (24056191199887655692545121399933 : Int) * 414453061838626399775558205440000 * 5180663272982829997194477568 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G011082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G011082Y * q11EdgeS005G011082P02AtanValue.hi)) = N3.frac (24056191199887655692545121399933) (414453061838626399775558205440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (828906123677252799551116410880000 : Nat) := by decide +kernel
  have hInt79 : (63819197774 : Int) * 828906123677252799551116410880000 ≤ (48112382358861682745244466126543 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (48112382358861682745244466126543 : Int) * 1099511627776 < ((63819197774 : Int)+1) * 828906123677252799551116410880000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G011082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G011082Y * q11EdgeS005G011082P02AtanValue.lo))) = N3.frac (63819197774) 1099511627776 := root129_rdn_cert (63819197774 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (414453061838626399775558205440000 : Nat) := by decide +kernel
  have hInt83 : ((63819197829 : Int)-1) * 414453061838626399775558205440000 < (24056191199887655692545121399933 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (24056191199887655692545121399933 : Int) * 1099511627776 ≤ (63819197829 : Int) * 414453061838626399775558205440000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G011082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G011082Y * q11EdgeS005G011082P02AtanValue.hi))) = N3.frac (63819197829) 1099511627776 := root129_rup_cert (63819197829 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G011082P02.g.lo = N3.frac (31909598887) (549755813888) := by simp only [q11EdgeS005G011082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (63819197774 : Int) * 549755813888 = (31909598887 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G011082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G011082Y * q11EdgeS005G011082P02AtanValue.lo))) = q11EdgeS005G011082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G011082P02.g.hi = N3.frac (63819197829) (1099511627776) := by simp only [q11EdgeS005G011082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (63819197829 : Int) * 1099511627776 = (63819197829 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G011082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G011082Y * q11EdgeS005G011082P02AtanValue.hi))) = q11EdgeS005G011082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G011082P02.l.lo = N3.frac (200634657683) (1099511627776) := by simp only [q11EdgeS005G011082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (200634657683 : Int) * 1099511627776 = (200634657683 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082P02LogValue.lo) = q11EdgeS005G011082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G011082P02.l.hi = N3.frac (100317328905) (549755813888) := by simp only [q11EdgeS005G011082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (100317328905 : Int) * 549755813888 = (100317328905 : Int) * 549755813888 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082P02LogValue.hi) = q11EdgeS005G011082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G011082P02.a.lo = N3.frac (382897172141) (1099511627776) := by simp only [q11EdgeS005G011082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (382897172141 : Int) * 1099511627776 = (382897172141 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G011082P02AtanValue.lo = q11EdgeS005G011082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G011082P02.a.hi = N3.frac (382897172143) (1099511627776) := by simp only [q11EdgeS005G011082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (382897172143 : Int) * 1099511627776 = (382897172143 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G011082P02AtanValue.hi = q11EdgeS005G011082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G011082P02_exact : edge (q11EdgeS005G011082X - pinnedEdge 2) q11EdgeS005G011082Y = q11EdgeS005G011082P02 := by
  rw [q11EdgeS005G011082P02U_exact]
  exact q11EdgeS005G011082P02AtU_exact

end Li2Lean.P0.Q11Data
end
