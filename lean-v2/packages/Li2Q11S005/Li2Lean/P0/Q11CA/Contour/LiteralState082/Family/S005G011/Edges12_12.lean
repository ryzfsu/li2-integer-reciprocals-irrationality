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

def q11EdgeS005G011082F03U : Rat := ((3324303910822299647349 : Rat) / 753885727751597005000)
def q11EdgeS005G011082F03LogArgument : Rat := ((11774331146165357795774136629210289762727801 : Rat) / 568343690507555038615793327924970025000000)
def q11EdgeS005G011082F03AtanArgument : Rat := ((3324303910822299647349 : Rat) / 850490831612500000000)
theorem q11EdgeS005G011082F03U_exact : q11EdgeS005G011082X + frequencyEdge 3 = q11EdgeS005G011082F03U := by
  have hBridge1 : q11EdgeS005G011082X = N3.frac (685703863691710129849) (753885727751597005000) := by simp only [q11EdgeS005G011082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (753885727751597005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (753885727751597005000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((685703863691710129849 : Int) * 2 + (7 : Int) * 753885727751597005000) * (753885727751597005000 : Int) = (3324303910822299647349 : Int) * 753885727751597005000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G011082X + frequencyEdge 3) = N3.frac (3324303910822299647349) (753885727751597005000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G011082F03U = N3.frac (3324303910822299647349) (753885727751597005000) := by simp only [q11EdgeS005G011082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (753885727751597005000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (753885727751597005000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (3324303910822299647349 : Int) * 753885727751597005000 = (3324303910822299647349 : Int) * 753885727751597005000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G011082X + frequencyEdge 3) = q11EdgeS005G011082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G011082F03LogArgument_exact : q11EdgeS005G011082F03U ^ 2 + q11EdgeS005G011082Y ^ 2 = q11EdgeS005G011082F03LogArgument := by
  have hBridge1 : q11EdgeS005G011082F03U = N3.frac (3324303910822299647349) (753885727751597005000) := by simp only [q11EdgeS005G011082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (753885727751597005000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (753885727751597005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (568343690507555038615793327924970025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (3324303910822299647349 : Int) * (3324303910822299647349 : Int) * (568343690507555038615793327924970025000000 : Int) = (11050996491508435966423980379210289762727801 : Int) * 753885727751597005000 * 753885727751597005000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G011082F03U * q11EdgeS005G011082F03U) = N3.frac (11050996491508435966423980379210289762727801) (568343690507555038615793327924970025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082F03U ^ 2) = (q11EdgeS005G011082F03U * q11EdgeS005G011082F03U) := pow_two q11EdgeS005G011082F03U
  have hBridge8 : (q11EdgeS005G011082F03U ^ 2) = N3.frac (11050996491508435966423980379210289762727801) (568343690507555038615793327924970025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((11050996491508435966423980379210289762727801 : Int) * 22733747620302201544631733116998801 + (28933386186276873174006250000000000 : Int) * 568343690507555038615793327924970025000000) * (568343690507555038615793327924970025000000 : Int) = (11774331146165357795774136629210289762727801 : Int) * 568343690507555038615793327924970025000000 * 22733747620302201544631733116998801 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G011082F03U ^ 2) + (q11EdgeS005G011082Y ^ 2)) = N3.frac (11774331146165357795774136629210289762727801) (568343690507555038615793327924970025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G011082F03LogArgument = N3.frac (11774331146165357795774136629210289762727801) (568343690507555038615793327924970025000000) := by simp only [q11EdgeS005G011082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (568343690507555038615793327924970025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (568343690507555038615793327924970025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (11774331146165357795774136629210289762727801 : Int) * 568343690507555038615793327924970025000000 = (11774331146165357795774136629210289762727801 : Int) * 568343690507555038615793327924970025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G011082F03U ^ 2) + (q11EdgeS005G011082Y ^ 2)) = q11EdgeS005G011082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G011082F03AtanArgument_exact : q11EdgeS005G011082F03U / q11EdgeS005G011082Y = q11EdgeS005G011082F03AtanArgument := by
  have hBridge1 : q11EdgeS005G011082F03U = N3.frac (3324303910822299647349) (753885727751597005000) := by simp only [q11EdgeS005G011082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G011082Y = N3.frac (170098166322500000) (150777145550319401) := by simp only [q11EdgeS005G011082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (753885727751597005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (150777145550319401 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (850490831612500000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (170098166322500000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (3324303910822299647349 : Int) * 150777145550319401 * (850490831612500000000 : Int) = (3324303910822299647349 : Int) * 753885727751597005000 * (170098166322500000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G011082F03U / q11EdgeS005G011082Y) = N3.frac (3324303910822299647349) (850490831612500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G011082F03AtanArgument = N3.frac (3324303910822299647349) (850490831612500000000) := by simp only [q11EdgeS005G011082F03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (850490831612500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (850490831612500000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3324303910822299647349 : Int) * 850490831612500000000 = (3324303910822299647349 : Int) * 850490831612500000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G011082F03U / q11EdgeS005G011082Y) = q11EdgeS005G011082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G011082F03LogK : Int := 4
def q11EdgeS005G011082F03LogDown : Rat := ((1423655947615 : Rat) / 1099511627776)
def q11EdgeS005G011082F03LogUp : Rat := ((44489248363 : Rat) / 34359738368)
def q11EdgeS005G011082F03LogY : Rat := ((324144319839 : Rat) / 2523167575391)
theorem q11EdgeS005G011082F03LogK_exact : logRed q11EdgeS005G011082F03LogArgument = q11EdgeS005G011082F03LogK := by
  have hBridge1 : q11EdgeS005G011082F03LogArgument = N3.frac (11774331146165357795774136629210289762727801) (568343690507555038615793327924970025000000) := by simp only [q11EdgeS005G011082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (568343690507555038615793327924970025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (177765954597232666608444862524946953112201 : Int) * 11774331146165357795774136629210289762727801 + (-3682763178162158272870794376893318981272727 : Int) * 568343690507555038615793327924970025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G011082F03LogArgument.num = (11774331146165357795774136629210289762727801 : Int) ∧ q11EdgeS005G011082F03LogArgument.den = (568343690507555038615793327924970025000000 : Nat) := N3.canonical hInt2 (177765954597232666608444862524946953112201) (-3682763178162158272870794376893318981272727) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 11774331146165357795774136629210289762727801 := by decide +kernel
  have hInt6 : (11774331146165357795774136629210289762727801 : Nat) < 2 ^ (143 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 11774331146165357795774136629210289762727801 = 143 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 568343690507555038615793327924970025000000 := by decide +kernel
  have hInt9 : (568343690507555038615793327924970025000000 : Nat) < 2 ^ (138 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 568343690507555038615793327924970025000000 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 5) = 32 := by decide +kernel
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (568343690507555038615793327924970025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (18186998096241761235705386493599040800000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (11774331146165357795774136629210289762727801 : Int) * 1 * (18186998096241761235705386493599040800000000 : Int) = (11774331146165357795774136629210289762727801 : Int) * 568343690507555038615793327924970025000000 * (32 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G011082F03LogArgument / pow2z (5 : Int)) = N3.frac (11774331146165357795774136629210289762727801) (18186998096241761235705386493599040800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (18186998096241761235705386493599040800000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (11774331146165357795774136629210289762727801 : Int) * 3 ≤ (4 : Int) * 18186998096241761235705386493599040800000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G011082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (18186998096241761235705386493599040800000000 : Int) := by decide +kernel
  have hInt44 : 0 < (3 : Int) := by decide +kernel
  have hInt45 : (11774331146165357795774136629210289762727801 : Int) * 3 < (2 : Int) * 18186998096241761235705386493599040800000000 := by decide +kernel
  have hBridge46 : (q11EdgeS005G011082F03LogArgument / pow2z (5 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (143 : Int) - 138 = 5 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G011082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G011082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 11774331146165357795774136629210289762727801 : Int) - (Nat.log2 568343690507555038615793327924970025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS005G011082F03LogArgument 5 he hBridge42 hBridge46
theorem q11EdgeS005G011082F03LogDown_exact : rdn (q11EdgeS005G011082F03LogArgument / pow2z q11EdgeS005G011082F03LogK) = q11EdgeS005G011082F03LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G011082F03LogK = pow2z (4 : Int) := by simp only [q11EdgeS005G011082F03LogK]
  have hBridge8 : pow2z q11EdgeS005G011082F03LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082F03LogArgument = N3.frac (11774331146165357795774136629210289762727801) (568343690507555038615793327924970025000000) := by simp only [q11EdgeS005G011082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (568343690507555038615793327924970025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (9093499048120880617852693246799520400000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11774331146165357795774136629210289762727801 : Int) * 1 * (9093499048120880617852693246799520400000000 : Int) = (11774331146165357795774136629210289762727801 : Int) * 568343690507555038615793327924970025000000 * (16 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G011082F03LogArgument / pow2z q11EdgeS005G011082F03LogK) = N3.frac (11774331146165357795774136629210289762727801) (9093499048120880617852693246799520400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (9093499048120880617852693246799520400000000 : Nat) := by decide +kernel
  have hInt17 : (1423655947615 : Int) * 9093499048120880617852693246799520400000000 ≤ (11774331146165357795774136629210289762727801 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (11774331146165357795774136629210289762727801 : Int) * 1099511627776 < ((1423655947615 : Int)+1) * 9093499048120880617852693246799520400000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G011082F03LogArgument / pow2z q11EdgeS005G011082F03LogK)) = N3.frac (1423655947615) 1099511627776 := root129_rdn_cert (1423655947615 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G011082F03LogDown = N3.frac (1423655947615) (1099511627776) := by simp only [q11EdgeS005G011082F03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1423655947615 : Int) * 1099511627776 = (1423655947615 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G011082F03LogArgument / pow2z q11EdgeS005G011082F03LogK)) = q11EdgeS005G011082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G011082F03LogUp_exact : rup (q11EdgeS005G011082F03LogArgument / pow2z q11EdgeS005G011082F03LogK) = q11EdgeS005G011082F03LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G011082F03LogK = pow2z (4 : Int) := by simp only [q11EdgeS005G011082F03LogK]
  have hBridge8 : pow2z q11EdgeS005G011082F03LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082F03LogArgument = N3.frac (11774331146165357795774136629210289762727801) (568343690507555038615793327924970025000000) := by simp only [q11EdgeS005G011082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (568343690507555038615793327924970025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (9093499048120880617852693246799520400000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11774331146165357795774136629210289762727801 : Int) * 1 * (9093499048120880617852693246799520400000000 : Int) = (11774331146165357795774136629210289762727801 : Int) * 568343690507555038615793327924970025000000 * (16 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G011082F03LogArgument / pow2z q11EdgeS005G011082F03LogK) = N3.frac (11774331146165357795774136629210289762727801) (9093499048120880617852693246799520400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (9093499048120880617852693246799520400000000 : Nat) := by decide +kernel
  have hInt17 : ((1423655947616 : Int)-1) * 9093499048120880617852693246799520400000000 < (11774331146165357795774136629210289762727801 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (11774331146165357795774136629210289762727801 : Int) * 1099511627776 ≤ (1423655947616 : Int) * 9093499048120880617852693246799520400000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G011082F03LogArgument / pow2z q11EdgeS005G011082F03LogK)) = N3.frac (1423655947616) 1099511627776 := root129_rup_cert (1423655947616 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G011082F03LogUp = N3.frac (44489248363) (34359738368) := by simp only [q11EdgeS005G011082F03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1423655947616 : Int) * 34359738368 = (44489248363 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G011082F03LogArgument / pow2z q11EdgeS005G011082F03LogK)) = q11EdgeS005G011082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G011082F03LogY_exact : logCoordinate q11EdgeS005G011082F03LogDown = q11EdgeS005G011082F03LogY := by
  have hBridge1 : q11EdgeS005G011082F03LogDown = N3.frac (1423655947615) (1099511627776) := by simp only [q11EdgeS005G011082F03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1423655947615 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (324144319839 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G011082F03LogDown - (1 : Rat)) = N3.frac (324144319839) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1423655947615 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2523167575391 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G011082F03LogDown + (1 : Rat)) = N3.frac (2523167575391) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2523167575391 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2523167575391 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (324144319839 : Int) * 1099511627776 * (2523167575391 : Int) = (324144319839 : Int) * 1099511627776 * (2523167575391 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G011082F03LogDown - (1 : Rat)) / (q11EdgeS005G011082F03LogDown + (1 : Rat))) = N3.frac (324144319839) (2523167575391) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G011082F03LogDown = ((q11EdgeS005G011082F03LogDown - (1 : Rat)) / (q11EdgeS005G011082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G011082F03LogDown = N3.frac (324144319839) (2523167575391) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G011082F03LogY = N3.frac (324144319839) (2523167575391) := by simp only [q11EdgeS005G011082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2523167575391 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2523167575391 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (324144319839 : Int) * 2523167575391 = (324144319839 : Int) * 2523167575391 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G011082F03LogDown = q11EdgeS005G011082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G011082F03LogH0 : Rat := ((4048816690316365539794771470721805448367713942965461662330431234460365482831151124142378029732882068735761920686354835754613772 : Rat) / 4026444151259912160085752689506671948514326681481919184395190394715335575330686197995116216547922713047865789930407543822184385)
def q11EdgeS005G011082F03LogH1 : Rat := ((638792338062707544307336769042361259180822334612518678640261558765283399878210177885807442311077057441 : Rat) / 1897364385086102782106533796093573064461783182675519730185882565514297958054650604238159766673778938755)
def q11EdgeS005G011082F03LogH2 : Rat := ((20105868389470751020462517110496329669429975027329296201317818035385680546912 : Rat) / 99343006565639968278223896172016256119435917257053789911431669563608118078785)
def q11EdgeS005G011082F03LogH3 : Rat := ((451638174400158998146713438078751455146464857469111 : Rat) / 3120865880399539739484186807880368850493587810312397)
def q11EdgeS005G011082F03LogH4 : Rat := ((70975746609304465717704980 : Rat) / 630271086736945269211485219)
def q11EdgeS005G011082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G011082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G011082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G011082F03LogP1 : Rat := ((105069540083887928985921 : Rat) / 6366374613504497668802881)
def q11EdgeS005G011082F03LogP2 : Rat := ((11039608253439732227243956522226924695416218241 : Rat) / 40530725719474542071223205297147647409007633900161)
def q11EdgeS005G011082F03LogP3 : Rat := ((1159926561895205956036637597828257653750313675982468608462747952384961 : Rat) / 258033783287376540982399730316925340569963421446892960808913427437943163841)
def q11EdgeS005G011082F03LogP4 : Rat := ((121872950389414655059178272165976002231332344302875882627016700120324379023957960614141134081 : Rat) / 1642739727347275136022972983630799190010201889762354744749681874904154076237792730942129668115825921)
def q11EdgeS005G011082F03LogP5 : Rat := ((12805134846082288083898423501105170970708963200085862803582914716147748024835206744602754219674556464279915222273601 : Rat) / 10458296496778992623599357635082264801335913458394595284143351674585287208651132981805496666358240813111339714104954659278401)
def q11EdgeS005G011082F03LogP6 : Rat := ((1345429628990033053745982181427934265453180336761584447771371360961570089914957331988930784244166700833164542766491495045050132847938971521 : Rat) / 66581433317596801112871553970720940867593521364533318623751023431854239142330677588770940874807025273256996210075926812739458899485800969064969873281)
theorem q11EdgeS005G011082F03LogH6_exact : hsum (q11EdgeS005G011082F03LogY ^ 2) 6 0 = q11EdgeS005G011082F03LogH6 := by
  have hBridge1 : q11EdgeS005G011082F03LogY = N3.frac (324144319839) (2523167575391) := by simp only [q11EdgeS005G011082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2523167575391 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2523167575391 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6366374613504497668802881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (324144319839 : Int) * (324144319839 : Int) * (6366374613504497668802881 : Int) = (105069540083887928985921 : Int) * 2523167575391 * 2523167575391 := by decide +kernel
  have hBridge6 : (q11EdgeS005G011082F03LogY * q11EdgeS005G011082F03LogY) = N3.frac (105069540083887928985921) (6366374613504497668802881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082F03LogY ^ 2) = (q11EdgeS005G011082F03LogY * q11EdgeS005G011082F03LogY) := pow_two q11EdgeS005G011082F03LogY
  have hBridge8 : (q11EdgeS005G011082F03LogY ^ 2) = N3.frac (105069540083887928985921) (6366374613504497668802881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082F03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G011082F03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G011082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G011082F03LogH5_exact : hsum (q11EdgeS005G011082F03LogY ^ 2) 5 1 = q11EdgeS005G011082F03LogH5 := by
  have hBridge1 : q11EdgeS005G011082F03LogY = N3.frac (324144319839) (2523167575391) := by simp only [q11EdgeS005G011082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2523167575391 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2523167575391 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6366374613504497668802881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (324144319839 : Int) * (324144319839 : Int) * (6366374613504497668802881 : Int) = (105069540083887928985921 : Int) * 2523167575391 * 2523167575391 := by decide +kernel
  have hBridge6 : (q11EdgeS005G011082F03LogY * q11EdgeS005G011082F03LogY) = N3.frac (105069540083887928985921) (6366374613504497668802881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082F03LogY ^ 2) = (q11EdgeS005G011082F03LogY * q11EdgeS005G011082F03LogY) := pow_two q11EdgeS005G011082F03LogY
  have hBridge8 : (q11EdgeS005G011082F03LogY ^ 2) = N3.frac (105069540083887928985921) (6366374613504497668802881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082F03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G011082F03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G011082F03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G011082F03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6366374613504497668802881 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (105069540083887928985921 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6366374613504497668802881 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G011082F03LogY ^ 2) * q11EdgeS005G011082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G011082F03LogY ^ 2) * q11EdgeS005G011082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G011082F03LogY ^ 2) * q11EdgeS005G011082F03LogH6)) = q11EdgeS005G011082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G011082F03LogY ^ 2) 5 0 q11EdgeS005G011082F03LogH6 q11EdgeS005G011082F03LogH5 q11EdgeS005G011082F03LogH6_exact hBridge32
theorem q11EdgeS005G011082F03LogH4_exact : hsum (q11EdgeS005G011082F03LogY ^ 2) 4 2 = q11EdgeS005G011082F03LogH4 := by
  have hBridge1 : q11EdgeS005G011082F03LogY = N3.frac (324144319839) (2523167575391) := by simp only [q11EdgeS005G011082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2523167575391 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2523167575391 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6366374613504497668802881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (324144319839 : Int) * (324144319839 : Int) * (6366374613504497668802881 : Int) = (105069540083887928985921 : Int) * 2523167575391 * 2523167575391 := by decide +kernel
  have hBridge6 : (q11EdgeS005G011082F03LogY * q11EdgeS005G011082F03LogY) = N3.frac (105069540083887928985921) (6366374613504497668802881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082F03LogY ^ 2) = (q11EdgeS005G011082F03LogY * q11EdgeS005G011082F03LogY) := pow_two q11EdgeS005G011082F03LogY
  have hBridge8 : (q11EdgeS005G011082F03LogY ^ 2) = N3.frac (105069540083887928985921) (6366374613504497668802881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082F03LogH4 = N3.frac (70975746609304465717704980) (630271086736945269211485219) := by simp only [q11EdgeS005G011082F03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G011082F03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G011082F03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6366374613504497668802881 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (70030120748549474356831691 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (105069540083887928985921 : Int) * (1 : Int) * (70030120748549474356831691 : Int) = (105069540083887928985921 : Int) * 6366374613504497668802881 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G011082F03LogY ^ 2) * q11EdgeS005G011082F03LogH5) = N3.frac (105069540083887928985921) (70030120748549474356831691) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (70030120748549474356831691 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (630271086736945269211485219 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 70030120748549474356831691 + (105069540083887928985921 : Int) * 9) * (630271086736945269211485219 : Int) = (70975746609304465717704980 : Int) * 9 * 70030120748549474356831691 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G011082F03LogY ^ 2) * q11EdgeS005G011082F03LogH5)) = N3.frac (70975746609304465717704980) (630271086736945269211485219) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (630271086736945269211485219 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (630271086736945269211485219 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (70975746609304465717704980 : Int) * 630271086736945269211485219 = (70975746609304465717704980 : Int) * 630271086736945269211485219 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G011082F03LogY ^ 2) * q11EdgeS005G011082F03LogH5)) = q11EdgeS005G011082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G011082F03LogY ^ 2) 4 1 q11EdgeS005G011082F03LogH5 q11EdgeS005G011082F03LogH4 q11EdgeS005G011082F03LogH5_exact hBridge32
theorem q11EdgeS005G011082F03LogH3_exact : hsum (q11EdgeS005G011082F03LogY ^ 2) 3 3 = q11EdgeS005G011082F03LogH3 := by
  have hBridge1 : q11EdgeS005G011082F03LogY = N3.frac (324144319839) (2523167575391) := by simp only [q11EdgeS005G011082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2523167575391 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2523167575391 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6366374613504497668802881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (324144319839 : Int) * (324144319839 : Int) * (6366374613504497668802881 : Int) = (105069540083887928985921 : Int) * 2523167575391 * 2523167575391 := by decide +kernel
  have hBridge6 : (q11EdgeS005G011082F03LogY * q11EdgeS005G011082F03LogY) = N3.frac (105069540083887928985921) (6366374613504497668802881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082F03LogY ^ 2) = (q11EdgeS005G011082F03LogY * q11EdgeS005G011082F03LogY) := pow_two q11EdgeS005G011082F03LogY
  have hBridge8 : (q11EdgeS005G011082F03LogY ^ 2) = N3.frac (105069540083887928985921) (6366374613504497668802881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082F03LogH3 = N3.frac (451638174400158998146713438078751455146464857469111) (3120865880399539739484186807880368850493587810312397) := by simp only [q11EdgeS005G011082F03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G011082F03LogH4 = N3.frac (70975746609304465717704980) (630271086736945269211485219) := by simp only [q11EdgeS005G011082F03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6366374613504497668802881 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (630271086736945269211485219 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (445837982914219962783455258268624121499083972901771 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (105069540083887928985921 : Int) * (70975746609304465717704980 : Int) * (445837982914219962783455258268624121499083972901771 : Int) = (828598783705576480465454258589619092482983509620 : Int) * 6366374613504497668802881 * 630271086736945269211485219 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G011082F03LogY ^ 2) * q11EdgeS005G011082F03LogH4) = N3.frac (828598783705576480465454258589619092482983509620) (445837982914219962783455258268624121499083972901771) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (445837982914219962783455258268624121499083972901771 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (3120865880399539739484186807880368850493587810312397 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 445837982914219962783455258268624121499083972901771 + (828598783705576480465454258589619092482983509620 : Int) * 7) * (3120865880399539739484186807880368850493587810312397 : Int) = (451638174400158998146713438078751455146464857469111 : Int) * 7 * 445837982914219962783455258268624121499083972901771 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G011082F03LogY ^ 2) * q11EdgeS005G011082F03LogH4)) = N3.frac (451638174400158998146713438078751455146464857469111) (3120865880399539739484186807880368850493587810312397) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3120865880399539739484186807880368850493587810312397 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3120865880399539739484186807880368850493587810312397 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (451638174400158998146713438078751455146464857469111 : Int) * 3120865880399539739484186807880368850493587810312397 = (451638174400158998146713438078751455146464857469111 : Int) * 3120865880399539739484186807880368850493587810312397 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G011082F03LogY ^ 2) * q11EdgeS005G011082F03LogH4)) = q11EdgeS005G011082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G011082F03LogY ^ 2) 3 2 q11EdgeS005G011082F03LogH4 q11EdgeS005G011082F03LogH3 q11EdgeS005G011082F03LogH4_exact hBridge32
theorem q11EdgeS005G011082F03LogH2_exact : hsum (q11EdgeS005G011082F03LogY ^ 2) 2 4 = q11EdgeS005G011082F03LogH2 := by
  have hBridge1 : q11EdgeS005G011082F03LogY = N3.frac (324144319839) (2523167575391) := by simp only [q11EdgeS005G011082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2523167575391 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2523167575391 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6366374613504497668802881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (324144319839 : Int) * (324144319839 : Int) * (6366374613504497668802881 : Int) = (105069540083887928985921 : Int) * 2523167575391 * 2523167575391 := by decide +kernel
  have hBridge6 : (q11EdgeS005G011082F03LogY * q11EdgeS005G011082F03LogY) = N3.frac (105069540083887928985921) (6366374613504497668802881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082F03LogY ^ 2) = (q11EdgeS005G011082F03LogY * q11EdgeS005G011082F03LogY) := pow_two q11EdgeS005G011082F03LogY
  have hBridge8 : (q11EdgeS005G011082F03LogY ^ 2) = N3.frac (105069540083887928985921) (6366374613504497668802881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082F03LogH2 = N3.frac (20105868389470751020462517110496329669429975027329296201317818035385680546912) (99343006565639968278223896172016256119435917257053789911431669563608118078785) := by simp only [q11EdgeS005G011082F03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G011082F03LogH3 = N3.frac (451638174400158998146713438078751455146464857469111) (3120865880399539739484186807880368850493587810312397) := by simp only [q11EdgeS005G011082F03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6366374613504497668802881 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3120865880399539739484186807880368850493587810312397 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (19868601313127993655644779234403251223887183451410757982286333912721623615757 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (105069540083887928985921 : Int) * (451638174400158998146713438078751455146464857469111 : Int) * (19868601313127993655644779234403251223887183451410757982286333912721623615757 : Int) = (47453415268551472963547575218615689108558315183707643806296824532811386231 : Int) * 6366374613504497668802881 * 3120865880399539739484186807880368850493587810312397 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G011082F03LogY ^ 2) * q11EdgeS005G011082F03LogH3) = N3.frac (47453415268551472963547575218615689108558315183707643806296824532811386231) (19868601313127993655644779234403251223887183451410757982286333912721623615757) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (19868601313127993655644779234403251223887183451410757982286333912721623615757 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (99343006565639968278223896172016256119435917257053789911431669563608118078785 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 19868601313127993655644779234403251223887183451410757982286333912721623615757 + (47453415268551472963547575218615689108558315183707643806296824532811386231 : Int) * 5) * (99343006565639968278223896172016256119435917257053789911431669563608118078785 : Int) = (20105868389470751020462517110496329669429975027329296201317818035385680546912 : Int) * 5 * 19868601313127993655644779234403251223887183451410757982286333912721623615757 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G011082F03LogY ^ 2) * q11EdgeS005G011082F03LogH3)) = N3.frac (20105868389470751020462517110496329669429975027329296201317818035385680546912) (99343006565639968278223896172016256119435917257053789911431669563608118078785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (99343006565639968278223896172016256119435917257053789911431669563608118078785 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (99343006565639968278223896172016256119435917257053789911431669563608118078785 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (20105868389470751020462517110496329669429975027329296201317818035385680546912 : Int) * 99343006565639968278223896172016256119435917257053789911431669563608118078785 = (20105868389470751020462517110496329669429975027329296201317818035385680546912 : Int) * 99343006565639968278223896172016256119435917257053789911431669563608118078785 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G011082F03LogY ^ 2) * q11EdgeS005G011082F03LogH3)) = q11EdgeS005G011082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G011082F03LogY ^ 2) 2 3 q11EdgeS005G011082F03LogH3 q11EdgeS005G011082F03LogH2 q11EdgeS005G011082F03LogH3_exact hBridge32
theorem q11EdgeS005G011082F03LogH1_exact : hsum (q11EdgeS005G011082F03LogY ^ 2) 1 5 = q11EdgeS005G011082F03LogH1 := by
  have hBridge1 : q11EdgeS005G011082F03LogY = N3.frac (324144319839) (2523167575391) := by simp only [q11EdgeS005G011082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2523167575391 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2523167575391 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6366374613504497668802881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (324144319839 : Int) * (324144319839 : Int) * (6366374613504497668802881 : Int) = (105069540083887928985921 : Int) * 2523167575391 * 2523167575391 := by decide +kernel
  have hBridge6 : (q11EdgeS005G011082F03LogY * q11EdgeS005G011082F03LogY) = N3.frac (105069540083887928985921) (6366374613504497668802881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082F03LogY ^ 2) = (q11EdgeS005G011082F03LogY * q11EdgeS005G011082F03LogY) := pow_two q11EdgeS005G011082F03LogY
  have hBridge8 : (q11EdgeS005G011082F03LogY ^ 2) = N3.frac (105069540083887928985921) (6366374613504497668802881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082F03LogH1 = N3.frac (638792338062707544307336769042361259180822334612518678640261558765283399878210177885807442311077057441) (1897364385086102782106533796093573064461783182675519730185882565514297958054650604238159766673778938755) := by simp only [q11EdgeS005G011082F03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G011082F03LogH2 = N3.frac (20105868389470751020462517110496329669429975027329296201317818035385680546912) (99343006565639968278223896172016256119435917257053789911431669563608118078785) := by simp only [q11EdgeS005G011082F03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6366374613504497668802881 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (99343006565639968278223896172016256119435917257053789911431669563608118078785 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (632454795028700927368844598697857688153927727558506576728627521838099319351550201412719922224592979585 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (105069540083887928985921 : Int) * (20105868389470751020462517110496329669429975027329296201317818035385680546912 : Int) * (632454795028700927368844598697857688153927727558506576728627521838099319351550201412719922224592979585 : Int) = (2112514344668872312830723448167857008964869018004033970544678975728026842219992157695840028828025952 : Int) * 6366374613504497668802881 * 99343006565639968278223896172016256119435917257053789911431669563608118078785 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G011082F03LogY ^ 2) * q11EdgeS005G011082F03LogH2) = N3.frac (2112514344668872312830723448167857008964869018004033970544678975728026842219992157695840028828025952) (632454795028700927368844598697857688153927727558506576728627521838099319351550201412719922224592979585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (632454795028700927368844598697857688153927727558506576728627521838099319351550201412719922224592979585 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1897364385086102782106533796093573064461783182675519730185882565514297958054650604238159766673778938755 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 632454795028700927368844598697857688153927727558506576728627521838099319351550201412719922224592979585 + (2112514344668872312830723448167857008964869018004033970544678975728026842219992157695840028828025952 : Int) * 3) * (1897364385086102782106533796093573064461783182675519730185882565514297958054650604238159766673778938755 : Int) = (638792338062707544307336769042361259180822334612518678640261558765283399878210177885807442311077057441 : Int) * 3 * 632454795028700927368844598697857688153927727558506576728627521838099319351550201412719922224592979585 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G011082F03LogY ^ 2) * q11EdgeS005G011082F03LogH2)) = N3.frac (638792338062707544307336769042361259180822334612518678640261558765283399878210177885807442311077057441) (1897364385086102782106533796093573064461783182675519730185882565514297958054650604238159766673778938755) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1897364385086102782106533796093573064461783182675519730185882565514297958054650604238159766673778938755 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1897364385086102782106533796093573064461783182675519730185882565514297958054650604238159766673778938755 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (638792338062707544307336769042361259180822334612518678640261558765283399878210177885807442311077057441 : Int) * 1897364385086102782106533796093573064461783182675519730185882565514297958054650604238159766673778938755 = (638792338062707544307336769042361259180822334612518678640261558765283399878210177885807442311077057441 : Int) * 1897364385086102782106533796093573064461783182675519730185882565514297958054650604238159766673778938755 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G011082F03LogY ^ 2) * q11EdgeS005G011082F03LogH2)) = q11EdgeS005G011082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G011082F03LogY ^ 2) 1 4 q11EdgeS005G011082F03LogH2 q11EdgeS005G011082F03LogH1 q11EdgeS005G011082F03LogH2_exact hBridge32
theorem q11EdgeS005G011082F03LogH0_exact : hsum (q11EdgeS005G011082F03LogY ^ 2) 0 6 = q11EdgeS005G011082F03LogH0 := by
  have hBridge1 : q11EdgeS005G011082F03LogY = N3.frac (324144319839) (2523167575391) := by simp only [q11EdgeS005G011082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2523167575391 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2523167575391 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6366374613504497668802881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (324144319839 : Int) * (324144319839 : Int) * (6366374613504497668802881 : Int) = (105069540083887928985921 : Int) * 2523167575391 * 2523167575391 := by decide +kernel
  have hBridge6 : (q11EdgeS005G011082F03LogY * q11EdgeS005G011082F03LogY) = N3.frac (105069540083887928985921) (6366374613504497668802881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082F03LogY ^ 2) = (q11EdgeS005G011082F03LogY * q11EdgeS005G011082F03LogY) := pow_two q11EdgeS005G011082F03LogY
  have hBridge8 : (q11EdgeS005G011082F03LogY ^ 2) = N3.frac (105069540083887928985921) (6366374613504497668802881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082F03LogH0 = N3.frac (4048816690316365539794771470721805448367713942965461662330431234460365482831151124142378029732882068735761920686354835754613772) (4026444151259912160085752689506671948514326681481919184395190394715335575330686197995116216547922713047865789930407543822184385) := by simp only [q11EdgeS005G011082F03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G011082F03LogH1 = N3.frac (638792338062707544307336769042361259180822334612518678640261558765283399878210177885807442311077057441) (1897364385086102782106533796093573064461783182675519730185882565514297958054650604238159766673778938755) := by simp only [q11EdgeS005G011082F03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6366374613504497668802881 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1897364385086102782106533796093573064461783182675519730185882565514297958054650604238159766673778938755 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4026444151259912160085752689506671948514326681481919184395190394715335575330686197995116216547922713047865789930407543822184385 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (105069540083887928985921 : Int) * (638792338062707544307336769042361259180822334612518678640261558765283399878210177885807442311077057441 : Int) * (4026444151259912160085752689506671948514326681481919184395190394715335575330686197995116216547922713047865789930407543822184385 : Int) = (22372539056453379709018781215133499853387261483542477935240839745029907500464926147261813184959355687896130755947291932429387 : Int) * 6366374613504497668802881 * 1897364385086102782106533796093573064461783182675519730185882565514297958054650604238159766673778938755 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G011082F03LogY ^ 2) * q11EdgeS005G011082F03LogH1) = N3.frac (22372539056453379709018781215133499853387261483542477935240839745029907500464926147261813184959355687896130755947291932429387) (4026444151259912160085752689506671948514326681481919184395190394715335575330686197995116216547922713047865789930407543822184385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4026444151259912160085752689506671948514326681481919184395190394715335575330686197995116216547922713047865789930407543822184385 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (4026444151259912160085752689506671948514326681481919184395190394715335575330686197995116216547922713047865789930407543822184385 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 4026444151259912160085752689506671948514326681481919184395190394715335575330686197995116216547922713047865789930407543822184385 + (22372539056453379709018781215133499853387261483542477935240839745029907500464926147261813184959355687896130755947291932429387 : Int) * 1) * (4026444151259912160085752689506671948514326681481919184395190394715335575330686197995116216547922713047865789930407543822184385 : Int) = (4048816690316365539794771470721805448367713942965461662330431234460365482831151124142378029732882068735761920686354835754613772 : Int) * 1 * 4026444151259912160085752689506671948514326681481919184395190394715335575330686197995116216547922713047865789930407543822184385 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G011082F03LogY ^ 2) * q11EdgeS005G011082F03LogH1)) = N3.frac (4048816690316365539794771470721805448367713942965461662330431234460365482831151124142378029732882068735761920686354835754613772) (4026444151259912160085752689506671948514326681481919184395190394715335575330686197995116216547922713047865789930407543822184385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4026444151259912160085752689506671948514326681481919184395190394715335575330686197995116216547922713047865789930407543822184385 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4026444151259912160085752689506671948514326681481919184395190394715335575330686197995116216547922713047865789930407543822184385 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (4048816690316365539794771470721805448367713942965461662330431234460365482831151124142378029732882068735761920686354835754613772 : Int) * 4026444151259912160085752689506671948514326681481919184395190394715335575330686197995116216547922713047865789930407543822184385 = (4048816690316365539794771470721805448367713942965461662330431234460365482831151124142378029732882068735761920686354835754613772 : Int) * 4026444151259912160085752689506671948514326681481919184395190394715335575330686197995116216547922713047865789930407543822184385 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G011082F03LogY ^ 2) * q11EdgeS005G011082F03LogH1)) = q11EdgeS005G011082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G011082F03LogY ^ 2) 0 5 q11EdgeS005G011082F03LogH1 q11EdgeS005G011082F03LogH0 q11EdgeS005G011082F03LogH1_exact hBridge32
theorem q11EdgeS005G011082F03LogP0_exact : (q11EdgeS005G011082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G011082F03LogP0 := by
  have hBridge1 : q11EdgeS005G011082F03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G011082F03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G011082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G011082F03LogP1_exact : (q11EdgeS005G011082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G011082F03LogP1 := by
  have hBridge1 : q11EdgeS005G011082F03LogP1 = N3.frac (105069540083887928985921) (6366374613504497668802881) := by simp only [q11EdgeS005G011082F03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G011082F03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G011082F03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G011082F03LogY = N3.frac (324144319839) (2523167575391) := by simp only [q11EdgeS005G011082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2523167575391 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2523167575391 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6366374613504497668802881 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (324144319839 : Int) * (324144319839 : Int) * (6366374613504497668802881 : Int) = (105069540083887928985921 : Int) * 2523167575391 * 2523167575391 := by decide +kernel
  have hBridge8 : (q11EdgeS005G011082F03LogY * q11EdgeS005G011082F03LogY) = N3.frac (105069540083887928985921) (6366374613504497668802881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082F03LogY ^ 2) = (q11EdgeS005G011082F03LogY * q11EdgeS005G011082F03LogY) := pow_two q11EdgeS005G011082F03LogY
  have hBridge10 : (q11EdgeS005G011082F03LogY ^ 2) = N3.frac (105069540083887928985921) (6366374613504497668802881) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6366374613504497668802881 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (6366374613504497668802881 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (105069540083887928985921 : Int) * (6366374613504497668802881 : Int) = (105069540083887928985921 : Int) * 1 * 6366374613504497668802881 := by decide +kernel
  have hBridge15 : (q11EdgeS005G011082F03LogP0 * (q11EdgeS005G011082F03LogY ^ 2)) = N3.frac (105069540083887928985921) (6366374613504497668802881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6366374613504497668802881 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (6366374613504497668802881 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (105069540083887928985921 : Int) * 6366374613504497668802881 = (105069540083887928985921 : Int) * 6366374613504497668802881 := by decide +kernel
  have hBridge19 : (q11EdgeS005G011082F03LogP0 * (q11EdgeS005G011082F03LogY ^ 2)) = q11EdgeS005G011082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082F03LogY ^ 2) 0 q11EdgeS005G011082F03LogP0 q11EdgeS005G011082F03LogP1 q11EdgeS005G011082F03LogP0_exact hBridge19
theorem q11EdgeS005G011082F03LogP2_exact : (q11EdgeS005G011082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G011082F03LogP2 := by
  have hBridge1 : q11EdgeS005G011082F03LogP2 = N3.frac (11039608253439732227243956522226924695416218241) (40530725719474542071223205297147647409007633900161) := by simp only [q11EdgeS005G011082F03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G011082F03LogP1 = N3.frac (105069540083887928985921) (6366374613504497668802881) := by simp only [q11EdgeS005G011082F03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G011082F03LogY = N3.frac (324144319839) (2523167575391) := by simp only [q11EdgeS005G011082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2523167575391 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2523167575391 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6366374613504497668802881 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (324144319839 : Int) * (324144319839 : Int) * (6366374613504497668802881 : Int) = (105069540083887928985921 : Int) * 2523167575391 * 2523167575391 := by decide +kernel
  have hBridge8 : (q11EdgeS005G011082F03LogY * q11EdgeS005G011082F03LogY) = N3.frac (105069540083887928985921) (6366374613504497668802881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082F03LogY ^ 2) = (q11EdgeS005G011082F03LogY * q11EdgeS005G011082F03LogY) := pow_two q11EdgeS005G011082F03LogY
  have hBridge10 : (q11EdgeS005G011082F03LogY ^ 2) = N3.frac (105069540083887928985921) (6366374613504497668802881) := hBridge9.trans hBridge8
  have hInt11 : (6366374613504497668802881 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6366374613504497668802881 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (40530725719474542071223205297147647409007633900161 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (105069540083887928985921 : Int) * (105069540083887928985921 : Int) * (40530725719474542071223205297147647409007633900161 : Int) = (11039608253439732227243956522226924695416218241 : Int) * 6366374613504497668802881 * 6366374613504497668802881 := by decide +kernel
  have hBridge15 : (q11EdgeS005G011082F03LogP1 * (q11EdgeS005G011082F03LogY ^ 2)) = N3.frac (11039608253439732227243956522226924695416218241) (40530725719474542071223205297147647409007633900161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (40530725719474542071223205297147647409007633900161 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (40530725719474542071223205297147647409007633900161 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (11039608253439732227243956522226924695416218241 : Int) * 40530725719474542071223205297147647409007633900161 = (11039608253439732227243956522226924695416218241 : Int) * 40530725719474542071223205297147647409007633900161 := by decide +kernel
  have hBridge19 : (q11EdgeS005G011082F03LogP1 * (q11EdgeS005G011082F03LogY ^ 2)) = q11EdgeS005G011082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082F03LogY ^ 2) 1 q11EdgeS005G011082F03LogP1 q11EdgeS005G011082F03LogP2 q11EdgeS005G011082F03LogP1_exact hBridge19
theorem q11EdgeS005G011082F03LogP3_exact : (q11EdgeS005G011082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G011082F03LogP3 := by
  have hBridge1 : q11EdgeS005G011082F03LogP3 = N3.frac (1159926561895205956036637597828257653750313675982468608462747952384961) (258033783287376540982399730316925340569963421446892960808913427437943163841) := by simp only [q11EdgeS005G011082F03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G011082F03LogP2 = N3.frac (11039608253439732227243956522226924695416218241) (40530725719474542071223205297147647409007633900161) := by simp only [q11EdgeS005G011082F03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G011082F03LogY = N3.frac (324144319839) (2523167575391) := by simp only [q11EdgeS005G011082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2523167575391 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2523167575391 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6366374613504497668802881 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (324144319839 : Int) * (324144319839 : Int) * (6366374613504497668802881 : Int) = (105069540083887928985921 : Int) * 2523167575391 * 2523167575391 := by decide +kernel
  have hBridge8 : (q11EdgeS005G011082F03LogY * q11EdgeS005G011082F03LogY) = N3.frac (105069540083887928985921) (6366374613504497668802881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082F03LogY ^ 2) = (q11EdgeS005G011082F03LogY * q11EdgeS005G011082F03LogY) := pow_two q11EdgeS005G011082F03LogY
  have hBridge10 : (q11EdgeS005G011082F03LogY ^ 2) = N3.frac (105069540083887928985921) (6366374613504497668802881) := hBridge9.trans hBridge8
  have hInt11 : (40530725719474542071223205297147647409007633900161 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6366374613504497668802881 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (258033783287376540982399730316925340569963421446892960808913427437943163841 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11039608253439732227243956522226924695416218241 : Int) * (105069540083887928985921 : Int) * (258033783287376540982399730316925340569963421446892960808913427437943163841 : Int) = (1159926561895205956036637597828257653750313675982468608462747952384961 : Int) * 40530725719474542071223205297147647409007633900161 * 6366374613504497668802881 := by decide +kernel
  have hBridge15 : (q11EdgeS005G011082F03LogP2 * (q11EdgeS005G011082F03LogY ^ 2)) = N3.frac (1159926561895205956036637597828257653750313675982468608462747952384961) (258033783287376540982399730316925340569963421446892960808913427437943163841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (258033783287376540982399730316925340569963421446892960808913427437943163841 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (258033783287376540982399730316925340569963421446892960808913427437943163841 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1159926561895205956036637597828257653750313675982468608462747952384961 : Int) * 258033783287376540982399730316925340569963421446892960808913427437943163841 = (1159926561895205956036637597828257653750313675982468608462747952384961 : Int) * 258033783287376540982399730316925340569963421446892960808913427437943163841 := by decide +kernel
  have hBridge19 : (q11EdgeS005G011082F03LogP2 * (q11EdgeS005G011082F03LogY ^ 2)) = q11EdgeS005G011082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082F03LogY ^ 2) 2 q11EdgeS005G011082F03LogP2 q11EdgeS005G011082F03LogP3 q11EdgeS005G011082F03LogP2_exact hBridge19
theorem q11EdgeS005G011082F03LogP4_exact : (q11EdgeS005G011082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G011082F03LogP4 := by
  have hBridge1 : q11EdgeS005G011082F03LogP4 = N3.frac (121872950389414655059178272165976002231332344302875882627016700120324379023957960614141134081) (1642739727347275136022972983630799190010201889762354744749681874904154076237792730942129668115825921) := by simp only [q11EdgeS005G011082F03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G011082F03LogP3 = N3.frac (1159926561895205956036637597828257653750313675982468608462747952384961) (258033783287376540982399730316925340569963421446892960808913427437943163841) := by simp only [q11EdgeS005G011082F03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G011082F03LogY = N3.frac (324144319839) (2523167575391) := by simp only [q11EdgeS005G011082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2523167575391 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2523167575391 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6366374613504497668802881 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (324144319839 : Int) * (324144319839 : Int) * (6366374613504497668802881 : Int) = (105069540083887928985921 : Int) * 2523167575391 * 2523167575391 := by decide +kernel
  have hBridge8 : (q11EdgeS005G011082F03LogY * q11EdgeS005G011082F03LogY) = N3.frac (105069540083887928985921) (6366374613504497668802881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082F03LogY ^ 2) = (q11EdgeS005G011082F03LogY * q11EdgeS005G011082F03LogY) := pow_two q11EdgeS005G011082F03LogY
  have hBridge10 : (q11EdgeS005G011082F03LogY ^ 2) = N3.frac (105069540083887928985921) (6366374613504497668802881) := hBridge9.trans hBridge8
  have hInt11 : (258033783287376540982399730316925340569963421446892960808913427437943163841 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6366374613504497668802881 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1642739727347275136022972983630799190010201889762354744749681874904154076237792730942129668115825921 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1159926561895205956036637597828257653750313675982468608462747952384961 : Int) * (105069540083887928985921 : Int) * (1642739727347275136022972983630799190010201889762354744749681874904154076237792730942129668115825921 : Int) = (121872950389414655059178272165976002231332344302875882627016700120324379023957960614141134081 : Int) * 258033783287376540982399730316925340569963421446892960808913427437943163841 * 6366374613504497668802881 := by decide +kernel
  have hBridge15 : (q11EdgeS005G011082F03LogP3 * (q11EdgeS005G011082F03LogY ^ 2)) = N3.frac (121872950389414655059178272165976002231332344302875882627016700120324379023957960614141134081) (1642739727347275136022972983630799190010201889762354744749681874904154076237792730942129668115825921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1642739727347275136022972983630799190010201889762354744749681874904154076237792730942129668115825921 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1642739727347275136022972983630799190010201889762354744749681874904154076237792730942129668115825921 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (121872950389414655059178272165976002231332344302875882627016700120324379023957960614141134081 : Int) * 1642739727347275136022972983630799190010201889762354744749681874904154076237792730942129668115825921 = (121872950389414655059178272165976002231332344302875882627016700120324379023957960614141134081 : Int) * 1642739727347275136022972983630799190010201889762354744749681874904154076237792730942129668115825921 := by decide +kernel
  have hBridge19 : (q11EdgeS005G011082F03LogP3 * (q11EdgeS005G011082F03LogY ^ 2)) = q11EdgeS005G011082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082F03LogY ^ 2) 3 q11EdgeS005G011082F03LogP3 q11EdgeS005G011082F03LogP4 q11EdgeS005G011082F03LogP3_exact hBridge19
theorem q11EdgeS005G011082F03LogP5_exact : (q11EdgeS005G011082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G011082F03LogP5 := by
  have hBridge1 : q11EdgeS005G011082F03LogP5 = N3.frac (12805134846082288083898423501105170970708963200085862803582914716147748024835206744602754219674556464279915222273601) (10458296496778992623599357635082264801335913458394595284143351674585287208651132981805496666358240813111339714104954659278401) := by simp only [q11EdgeS005G011082F03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G011082F03LogP4 = N3.frac (121872950389414655059178272165976002231332344302875882627016700120324379023957960614141134081) (1642739727347275136022972983630799190010201889762354744749681874904154076237792730942129668115825921) := by simp only [q11EdgeS005G011082F03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G011082F03LogY = N3.frac (324144319839) (2523167575391) := by simp only [q11EdgeS005G011082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2523167575391 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2523167575391 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6366374613504497668802881 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (324144319839 : Int) * (324144319839 : Int) * (6366374613504497668802881 : Int) = (105069540083887928985921 : Int) * 2523167575391 * 2523167575391 := by decide +kernel
  have hBridge8 : (q11EdgeS005G011082F03LogY * q11EdgeS005G011082F03LogY) = N3.frac (105069540083887928985921) (6366374613504497668802881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082F03LogY ^ 2) = (q11EdgeS005G011082F03LogY * q11EdgeS005G011082F03LogY) := pow_two q11EdgeS005G011082F03LogY
  have hBridge10 : (q11EdgeS005G011082F03LogY ^ 2) = N3.frac (105069540083887928985921) (6366374613504497668802881) := hBridge9.trans hBridge8
  have hInt11 : (1642739727347275136022972983630799190010201889762354744749681874904154076237792730942129668115825921 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6366374613504497668802881 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (10458296496778992623599357635082264801335913458394595284143351674585287208651132981805496666358240813111339714104954659278401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (121872950389414655059178272165976002231332344302875882627016700120324379023957960614141134081 : Int) * (105069540083887928985921 : Int) * (10458296496778992623599357635082264801335913458394595284143351674585287208651132981805496666358240813111339714104954659278401 : Int) = (12805134846082288083898423501105170970708963200085862803582914716147748024835206744602754219674556464279915222273601 : Int) * 1642739727347275136022972983630799190010201889762354744749681874904154076237792730942129668115825921 * 6366374613504497668802881 := by decide +kernel
  have hBridge15 : (q11EdgeS005G011082F03LogP4 * (q11EdgeS005G011082F03LogY ^ 2)) = N3.frac (12805134846082288083898423501105170970708963200085862803582914716147748024835206744602754219674556464279915222273601) (10458296496778992623599357635082264801335913458394595284143351674585287208651132981805496666358240813111339714104954659278401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10458296496778992623599357635082264801335913458394595284143351674585287208651132981805496666358240813111339714104954659278401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (10458296496778992623599357635082264801335913458394595284143351674585287208651132981805496666358240813111339714104954659278401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (12805134846082288083898423501105170970708963200085862803582914716147748024835206744602754219674556464279915222273601 : Int) * 10458296496778992623599357635082264801335913458394595284143351674585287208651132981805496666358240813111339714104954659278401 = (12805134846082288083898423501105170970708963200085862803582914716147748024835206744602754219674556464279915222273601 : Int) * 10458296496778992623599357635082264801335913458394595284143351674585287208651132981805496666358240813111339714104954659278401 := by decide +kernel
  have hBridge19 : (q11EdgeS005G011082F03LogP4 * (q11EdgeS005G011082F03LogY ^ 2)) = q11EdgeS005G011082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082F03LogY ^ 2) 4 q11EdgeS005G011082F03LogP4 q11EdgeS005G011082F03LogP5 q11EdgeS005G011082F03LogP4_exact hBridge19
theorem q11EdgeS005G011082F03LogP6_exact : (q11EdgeS005G011082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G011082F03LogP6 := by
  have hBridge1 : q11EdgeS005G011082F03LogP6 = N3.frac (1345429628990033053745982181427934265453180336761584447771371360961570089914957331988930784244166700833164542766491495045050132847938971521) (66581433317596801112871553970720940867593521364533318623751023431854239142330677588770940874807025273256996210075926812739458899485800969064969873281) := by simp only [q11EdgeS005G011082F03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G011082F03LogP5 = N3.frac (12805134846082288083898423501105170970708963200085862803582914716147748024835206744602754219674556464279915222273601) (10458296496778992623599357635082264801335913458394595284143351674585287208651132981805496666358240813111339714104954659278401) := by simp only [q11EdgeS005G011082F03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G011082F03LogY = N3.frac (324144319839) (2523167575391) := by simp only [q11EdgeS005G011082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2523167575391 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2523167575391 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6366374613504497668802881 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (324144319839 : Int) * (324144319839 : Int) * (6366374613504497668802881 : Int) = (105069540083887928985921 : Int) * 2523167575391 * 2523167575391 := by decide +kernel
  have hBridge8 : (q11EdgeS005G011082F03LogY * q11EdgeS005G011082F03LogY) = N3.frac (105069540083887928985921) (6366374613504497668802881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082F03LogY ^ 2) = (q11EdgeS005G011082F03LogY * q11EdgeS005G011082F03LogY) := pow_two q11EdgeS005G011082F03LogY
  have hBridge10 : (q11EdgeS005G011082F03LogY ^ 2) = N3.frac (105069540083887928985921) (6366374613504497668802881) := hBridge9.trans hBridge8
  have hInt11 : (10458296496778992623599357635082264801335913458394595284143351674585287208651132981805496666358240813111339714104954659278401 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6366374613504497668802881 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (66581433317596801112871553970720940867593521364533318623751023431854239142330677588770940874807025273256996210075926812739458899485800969064969873281 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (12805134846082288083898423501105170970708963200085862803582914716147748024835206744602754219674556464279915222273601 : Int) * (105069540083887928985921 : Int) * (66581433317596801112871553970720940867593521364533318623751023431854239142330677588770940874807025273256996210075926812739458899485800969064969873281 : Int) = (1345429628990033053745982181427934265453180336761584447771371360961570089914957331988930784244166700833164542766491495045050132847938971521 : Int) * 10458296496778992623599357635082264801335913458394595284143351674585287208651132981805496666358240813111339714104954659278401 * 6366374613504497668802881 := by decide +kernel
  have hBridge15 : (q11EdgeS005G011082F03LogP5 * (q11EdgeS005G011082F03LogY ^ 2)) = N3.frac (1345429628990033053745982181427934265453180336761584447771371360961570089914957331988930784244166700833164542766491495045050132847938971521) (66581433317596801112871553970720940867593521364533318623751023431854239142330677588770940874807025273256996210075926812739458899485800969064969873281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (66581433317596801112871553970720940867593521364533318623751023431854239142330677588770940874807025273256996210075926812739458899485800969064969873281 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (66581433317596801112871553970720940867593521364533318623751023431854239142330677588770940874807025273256996210075926812739458899485800969064969873281 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1345429628990033053745982181427934265453180336761584447771371360961570089914957331988930784244166700833164542766491495045050132847938971521 : Int) * 66581433317596801112871553970720940867593521364533318623751023431854239142330677588770940874807025273256996210075926812739458899485800969064969873281 = (1345429628990033053745982181427934265453180336761584447771371360961570089914957331988930784244166700833164542766491495045050132847938971521 : Int) * 66581433317596801112871553970720940867593521364533318623751023431854239142330677588770940874807025273256996210075926812739458899485800969064969873281 := by decide +kernel
  have hBridge19 : (q11EdgeS005G011082F03LogP5 * (q11EdgeS005G011082F03LogY ^ 2)) = q11EdgeS005G011082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082F03LogY ^ 2) 5 q11EdgeS005G011082F03LogP5 q11EdgeS005G011082F03LogP6 q11EdgeS005G011082F03LogP5_exact hBridge19
def q11EdgeS005G011082F03LogPositive : QI := ⟨((3332565636537 : Rat) / 1099511627776), ((1666282818275 : Rat) / 549755813888)⟩
theorem q11EdgeS005G011082F03LogPositive_exact : logPos q11EdgeS005G011082F03LogArgument q11EdgeS005G011082F03LogK = q11EdgeS005G011082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G011082F03LogArgument q11EdgeS005G011082F03LogK q11EdgeS005G011082F03LogDown q11EdgeS005G011082F03LogUp q11EdgeS005G011082F03LogY q11EdgeS005G011082F03LogH0 q11EdgeS005G011082F03LogP6 q11EdgeS005G011082F03LogPositive
    q11EdgeS005G011082F03LogDown_exact q11EdgeS005G011082F03LogUp_exact q11EdgeS005G011082F03LogY_exact q11EdgeS005G011082F03LogH0_exact q11EdgeS005G011082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G011082F03LogDown = N3.frac (1423655947615) (1099511627776) := by simp only [q11EdgeS005G011082F03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G011082F03LogUp = N3.frac (44489248363) (34359738368) := by simp only [q11EdgeS005G011082F03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G011082F03LogY = N3.frac (324144319839) (2523167575391) := by simp only [q11EdgeS005G011082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G011082F03LogH0 = N3.frac (4048816690316365539794771470721805448367713942965461662330431234460365482831151124142378029732882068735761920686354835754613772) (4026444151259912160085752689506671948514326681481919184395190394715335575330686197995116216547922713047865789930407543822184385) := by simp only [q11EdgeS005G011082F03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G011082F03LogP6 = N3.frac (1345429628990033053745982181427934265453180336761584447771371360961570089914957331988930784244166700833164542766491495045050132847938971521) (66581433317596801112871553970720940867593521364533318623751023431854239142330677588770940874807025273256996210075926812739458899485800969064969873281) := by simp only [q11EdgeS005G011082F03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1423655947615 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G011082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2523167575391 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2523167575391 ≤ (324144319839 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G011082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2523167575391 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4026444151259912160085752689506671948514326681481919184395190394715335575330686197995116216547922713047865789930407543822184385 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (10159393326581745422819206060225806708250527237541633167295820790995705523252053527235605549366487463838642164905881344970316555537790469535 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (324144319839 : Int) * (4048816690316365539794771470721805448367713942965461662330431234460365482831151124142378029732882068735761920686354835754613772 : Int) * (10159393326581745422819206060225806708250527237541633167295820790995705523252053527235605549366487463838642164905881344970316555537790469535 : Int) = (1312400932235389405627274286025561329447237068809856409204727920165716307635656313216551378643781977023552794396314752283887839431082222708 : Int) * 2523167575391 * 4026444151259912160085752689506671948514326681481919184395190394715335575330686197995116216547922713047865789930407543822184385 := by decide +kernel
  have hBridge21 : (q11EdgeS005G011082F03LogY * q11EdgeS005G011082F03LogH0) = N3.frac (1312400932235389405627274286025561329447237068809856409204727920165716307635656313216551378643781977023552794396314752283887839431082222708) (10159393326581745422819206060225806708250527237541633167295820790995705523252053527235605549366487463838642164905881344970316555537790469535) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (10159393326581745422819206060225806708250527237541633167295820790995705523252053527235605549366487463838642164905881344970316555537790469535 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (10159393326581745422819206060225806708250527237541633167295820790995705523252053527235605549366487463838642164905881344970316555537790469535 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (1312400932235389405627274286025561329447237068809856409204727920165716307635656313216551378643781977023552794396314752283887839431082222708 : Int) * (10159393326581745422819206060225806708250527237541633167295820790995705523252053527235605549366487463838642164905881344970316555537790469535 : Int) = (2624801864470778811254548572051122658894474137619712818409455840331432615271312626433102757287563954047105588792629504567775678862164445416 : Int) * 1 * 10159393326581745422819206060225806708250527237541633167295820790995705523252053527235605549366487463838642164905881344970316555537790469535 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G011082F03LogY * q11EdgeS005G011082F03LogH0)) = N3.frac (2624801864470778811254548572051122658894474137619712818409455840331432615271312626433102757287563954047105588792629504567775678862164445416) (10159393326581745422819206060225806708250527237541633167295820790995705523252053527235605549366487463838642164905881344970316555537790469535) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2523167575391 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (66581433317596801112871553970720940867593521364533318623751023431854239142330677588770940874807025273256996210075926812739458899485800969064969873281 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (167996113670018265918901769353918354973156229266289291412124734778206488492079583124417317054764658433737114361004952340116987002008885607747258231518881284027871 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (324144319839 : Int) * (1345429628990033053745982181427934265453180336761584447771371360961570089914957331988930784244166700833164542766491495045050132847938971521 : Int) * (167996113670018265918901769353918354973156229266289291412124734778206488492079583124417317054764658433737114361004952340116987002008885607747258231518881284027871 : Int) = (436113371980212380716619525277971250270123215358992758726811589175171893813009917730258086135674272944898715329015813061756013975651769936655736305119 : Int) * 2523167575391 * 66581433317596801112871553970720940867593521364533318623751023431854239142330677588770940874807025273256996210075926812739458899485800969064969873281 := by decide +kernel
  have hBridge31 : (q11EdgeS005G011082F03LogY * q11EdgeS005G011082F03LogP6) = N3.frac (436113371980212380716619525277971250270123215358992758726811589175171893813009917730258086135674272944898715329015813061756013975651769936655736305119) (167996113670018265918901769353918354973156229266289291412124734778206488492079583124417317054764658433737114361004952340116987002008885607747258231518881284027871) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2523167575391 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2523167575391 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (6366374613504497668802881 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (324144319839 : Int) * (324144319839 : Int) * (6366374613504497668802881 : Int) = (105069540083887928985921 : Int) * 2523167575391 * 2523167575391 := by decide +kernel
  have hBridge36 : (q11EdgeS005G011082F03LogY * q11EdgeS005G011082F03LogY) = N3.frac (105069540083887928985921) (6366374613504497668802881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G011082F03LogY ^ 2) = (q11EdgeS005G011082F03LogY * q11EdgeS005G011082F03LogY) := pow_two q11EdgeS005G011082F03LogY
  have hBridge38 : (q11EdgeS005G011082F03LogY ^ 2) = N3.frac (105069540083887928985921) (6366374613504497668802881) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (6366374613504497668802881 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (6366374613504497668802881 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 6366374613504497668802881 - (105069540083887928985921 : Int) * 1) * (6366374613504497668802881 : Int) = (6261305073420609739816960 : Int) * 1 * 6366374613504497668802881 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G011082F03LogY ^ 2)) = N3.frac (6261305073420609739816960) (6366374613504497668802881) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (167996113670018265918901769353918354973156229266289291412124734778206488492079583124417317054764658433737114361004952340116987002008885607747258231518881284027871 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (6366374613504497668802881 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (165223535009355241945153591021467118736861378106306187676523398624603467181812138211469082966379051908468011578387756494420210126543107384076951476090797671055360 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (6261305073420609739816960 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (436113371980212380716619525277971250270123215358992758726811589175171893813009917730258086135674272944898715329015813061756013975651769936655736305119 : Int) * 6366374613504497668802881 * (165223535009355241945153591021467118736861378106306187676523398624603467181812138211469082966379051908468011578387756494420210126543107384076951476090797671055360 : Int) = (436113371980212380716619525277971250270123215358992758726811589175171893813009917730258086135674272944898715329015813061756013975651769936655736305119 : Int) * 167996113670018265918901769353918354973156229266289291412124734778206488492079583124417317054764658433737114361004952340116987002008885607747258231518881284027871 * (6261305073420609739816960 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G011082F03LogY * q11EdgeS005G011082F03LogP6) / ((1 : Rat) - (q11EdgeS005G011082F03LogY ^ 2))) = N3.frac (436113371980212380716619525277971250270123215358992758726811589175171893813009917730258086135674272944898715329015813061756013975651769936655736305119) (165223535009355241945153591021467118736861378106306187676523398624603467181812138211469082966379051908468011578387756494420210126543107384076951476090797671055360) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (165223535009355241945153591021467118736861378106306187676523398624603467181812138211469082966379051908468011578387756494420210126543107384076951476090797671055360 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (82611767504677620972576795510733559368430689053153093838261699312301733590906069105734541483189525954234005789193878247210105063271553692038475738045398835527680 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (436113371980212380716619525277971250270123215358992758726811589175171893813009917730258086135674272944898715329015813061756013975651769936655736305119 : Int) * (82611767504677620972576795510733559368430689053153093838261699312301733590906069105734541483189525954234005789193878247210105063271553692038475738045398835527680 : Int) = (436113371980212380716619525277971250270123215358992758726811589175171893813009917730258086135674272944898715329015813061756013975651769936655736305119 : Int) * 1 * 165223535009355241945153591021467118736861378106306187676523398624603467181812138211469082966379051908468011578387756494420210126543107384076951476090797671055360 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G011082F03LogY * q11EdgeS005G011082F03LogP6) / ((1 : Rat) - (q11EdgeS005G011082F03LogY ^ 2)))) = N3.frac (436113371980212380716619525277971250270123215358992758726811589175171893813009917730258086135674272944898715329015813061756013975651769936655736305119) (82611767504677620972576795510733559368430689053153093838261699312301733590906069105734541483189525954234005789193878247210105063271553692038475738045398835527680) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge60 : (q11EdgeS005G011082F03LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS005G011082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS005G011082F03LogK : Rat) = N3.frac (4) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (4 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G011082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((44489248363 : Int) * 1099511627776 - (1423655947615 : Int) * 34359738368) * (1099511627776 : Int) = (1 : Int) * 34359738368 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G011082F03LogUp - q11EdgeS005G011082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1423655947615 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1423655947615 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1423655947615 : Int) = (1 : Int) * 1099511627776 * (1423655947615 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G011082F03LogUp - q11EdgeS005G011082F03LogDown) / q11EdgeS005G011082F03LogDown) = N3.frac (1) (1423655947615) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (10159393326581745422819206060225806708250527237541633167295820790995705523252053527235605549366487463838642164905881344970316555537790469535 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (82611767504677620972576795510733559368430689053153093838261699312301733590906069105734541483189525954234005789193878247210105063271553692038475738045398835527680 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (578282372532743346808037568575134915579014823372071656867831895186112135136342483740141790382326681679638040524357147730470735442900875844269330166317791848693760 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((2624801864470778811254548572051122658894474137619712818409455840331432615271312626433102757287563954047105588792629504567775678862164445416 : Int) * 82611767504677620972576795510733559368430689053153093838261699312301733590906069105734541483189525954234005789193878247210105063271553692038475738045398835527680 - (436113371980212380716619525277971250270123215358992758726811589175171893813009917730258086135674272944898715329015813061756013975651769936655736305119 : Int) * 10159393326581745422819206060225806708250527237541633167295820790995705523252053527235605549366487463838642164905881344970316555537790469535) * (578282372532743346808037568575134915579014823372071656867831895186112135136342483740141790382326681679638040524357147730470735442900875844269330166317791848693760 : Int) = (149406229367263234218457970140757788001026754767955355471461239102663530108660575001282217818600878126875474228705276131474372338073772865733030504377385952691943 : Int) * 10159393326581745422819206060225806708250527237541633167295820790995705523252053527235605549366487463838642164905881344970316555537790469535 * 82611767504677620972576795510733559368430689053153093838261699312301733590906069105734541483189525954234005789193878247210105063271553692038475738045398835527680 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G011082F03LogY * q11EdgeS005G011082F03LogH0)) - ((2 : Rat) * ((q11EdgeS005G011082F03LogY * q11EdgeS005G011082F03LogP6) / ((1 : Rat) - (q11EdgeS005G011082F03LogY ^ 2))))) = N3.frac (149406229367263234218457970140757788001026754767955355471461239102663530108660575001282217818600878126875474228705276131474372338073772865733030504377385952691943) (578282372532743346808037568575134915579014823372071656867831895186112135136342483740141790382326681679638040524357147730470735442900875844269330166317791848693760) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G011082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (578282372532743346808037568575134915579014823372071656867831895186112135136342483740141790382326681679638040524357147730470735442900875844269330166317791848693760 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (55149304631494841271213299615396014745618326508719602286132039564715589059480903982175997770531337898219875385699953816458772224702918610026295677787570176000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((149406229367263234218457970140757788001026754767955355471461239102663530108660575001282217818600878126875474228705276131474372338073772865733030504377385952691943 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 578282372532743346808037568575134915579014823372071656867831895186112135136342483740141790382326681679638040524357147730470735442900875844269330166317791848693760) * (55149304631494841271213299615396014745618326508719602286132039564715589059480903982175997770531337898219875385699953816458772224702918610026295677787570176000000000000000000000 : Int) = (167154828426514747267384174278021075245572340700893412616285281318332316507197923347157859343668772512741816813980096879982960296724415437338768940752466613076858599039393573943 : Int) * 578282372532743346808037568575134915579014823372071656867831895186112135136342483740141790382326681679638040524357147730470735442900875844269330166317791848693760 * 250000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G011082F03LogY * q11EdgeS005G011082F03LogH0)) - ((2 : Rat) * ((q11EdgeS005G011082F03LogY * q11EdgeS005G011082F03LogP6) / ((1 : Rat) - (q11EdgeS005G011082F03LogY ^ 2))))) + ((q11EdgeS005G011082F03LogK : Rat) * L2.lo)) = N3.frac (167154828426514747267384174278021075245572340700893412616285281318332316507197923347157859343668772512741816813980096879982960296724415437338768940752466613076858599039393573943) (55149304631494841271213299615396014745618326508719602286132039564715589059480903982175997770531337898219875385699953816458772224702918610026295677787570176000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (10159393326581745422819206060225806708250527237541633167295820790995705523252053527235605549366487463838642164905881344970316555537790469535 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (82611767504677620972576795510733559368430689053153093838261699312301733590906069105734541483189525954234005789193878247210105063271553692038475738045398835527680 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (578282372532743346808037568575134915579014823372071656867831895186112135136342483740141790382326681679638040524357147730470735442900875844269330166317791848693760 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((2624801864470778811254548572051122658894474137619712818409455840331432615271312626433102757287563954047105588792629504567775678862164445416 : Int) * 82611767504677620972576795510733559368430689053153093838261699312301733590906069105734541483189525954234005789193878247210105063271553692038475738045398835527680 + (436113371980212380716619525277971250270123215358992758726811589175171893813009917730258086135674272944898715329015813061756013975651769936655736305119 : Int) * 10159393326581745422819206060225806708250527237541633167295820790995705523252053527235605549366487463838642164905881344970316555537790469535) * (578282372532743346808037568575134915579014823372071656867831895186112135136342483740141790382326681679638040524357147730470735442900875844269330166317791848693760 : Int) = (149406229373368821426180943470790461354918352271737080486487137724838892357112981514664356666824491332774914049933858146080593720938357061392155283490566260963609 : Int) * 10159393326581745422819206060225806708250527237541633167295820790995705523252053527235605549366487463838642164905881344970316555537790469535 * 82611767504677620972576795510733559368430689053153093838261699312301733590906069105734541483189525954234005789193878247210105063271553692038475738045398835527680 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G011082F03LogY * q11EdgeS005G011082F03LogH0)) + ((2 : Rat) * ((q11EdgeS005G011082F03LogY * q11EdgeS005G011082F03LogP6) / ((1 : Rat) - (q11EdgeS005G011082F03LogY ^ 2))))) = N3.frac (149406229373368821426180943470790461354918352271737080486487137724838892357112981514664356666824491332774914049933858146080593720938357061392155283490566260963609) (578282372532743346808037568575134915579014823372071656867831895186112135136342483740141790382326681679638040524357147730470735442900875844269330166317791848693760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (578282372532743346808037568575134915579014823372071656867831895186112135136342483740141790382326681679638040524357147730470735442900875844269330166317791848693760 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1423655947615 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (578282372532743346808037568575134915579014823372071656867831895186112135136342483740141790382326681679638040524357147730470735442900875844269330166317791848693760 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((149406229373368821426180943470790461354918352271737080486487137724838892357112981514664356666824491332774914049933858146080593720938357061392155283490566260963609 : Int) * 1423655947615 + (1 : Int) * 578282372532743346808037568575134915579014823372071656867831895186112135136342483740141790382326681679638040524357147730470735442900875844269330166317791848693760) * (578282372532743346808037568575134915579014823372071656867831895186112135136342483740141790382326681679638040524357147730470735442900875844269330166317791848693760 : Int) = (149406229373775016738680089888236686177835982839879308760383851386669543209695878680616953728310509623940332426550175360049512056190874332169659192808415249611033 : Int) * 578282372532743346808037568575134915579014823372071656867831895186112135136342483740141790382326681679638040524357147730470735442900875844269330166317791848693760 * 1423655947615 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G011082F03LogY * q11EdgeS005G011082F03LogH0)) + ((2 : Rat) * ((q11EdgeS005G011082F03LogY * q11EdgeS005G011082F03LogP6) / ((1 : Rat) - (q11EdgeS005G011082F03LogY ^ 2))))) + ((q11EdgeS005G011082F03LogUp - q11EdgeS005G011082F03LogDown) / q11EdgeS005G011082F03LogDown)) = N3.frac (149406229373775016738680089888236686177835982839879308760383851386669543209695878680616953728310509623940332426550175360049512056190874332169659192808415249611033) (578282372532743346808037568575134915579014823372071656867831895186112135136342483740141790382326681679638040524357147730470735442900875844269330166317791848693760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (125000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G011082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (578282372532743346808037568575134915579014823372071656867831895186112135136342483740141790382326681679638040524357147730470735442900875844269330166317791848693760 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (125000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (55149304631494841271213299615396014745618326508719602286132039564715589059480903982175997770531337898219875385699953816458772224702918610026295677787570176000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((149406229373775016738680089888236686177835982839879308760383851386669543209695878680616953728310509623940332426550175360049512056190874332169659192808415249611033 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 578282372532743346808037568575134915579014823372071656867831895186112135136342483740141790382326681679638040524357147730470735442900875844269330166317791848693760) * (55149304631494841271213299615396014745618326508719602286132039564715589059480903982175997770531337898219875385699953816458772224702918610026295677787570176000000000000000000000 : Int) = (167154828427135759241960671283255781319718742902185879061372587491417939268781884000470464672252966832660013049577154790453321231956056258543766158903810225776001753247125885897 : Int) * 578282372532743346808037568575134915579014823372071656867831895186112135136342483740141790382326681679638040524357147730470735442900875844269330166317791848693760 * 125000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G011082F03LogY * q11EdgeS005G011082F03LogH0)) + ((2 : Rat) * ((q11EdgeS005G011082F03LogY * q11EdgeS005G011082F03LogP6) / ((1 : Rat) - (q11EdgeS005G011082F03LogY ^ 2))))) + ((q11EdgeS005G011082F03LogUp - q11EdgeS005G011082F03LogDown) / q11EdgeS005G011082F03LogDown)) + ((q11EdgeS005G011082F03LogK : Rat) * L2.hi)) = N3.frac (167154828427135759241960671283255781319718742902185879061372587491417939268781884000470464672252966832660013049577154790453321231956056258543766158903810225776001753247125885897) (55149304631494841271213299615396014745618326508719602286132039564715589059480903982175997770531337898219875385699953816458772224702918610026295677787570176000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (55149304631494841271213299615396014745618326508719602286132039564715589059480903982175997770531337898219875385699953816458772224702918610026295677787570176000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (3332565636537 : Int) * 55149304631494841271213299615396014745618326508719602286132039564715589059480903982175997770531337898219875385699953816458772224702918610026295677787570176000000000000000000000 ≤ (167154828426514747267384174278021075245572340700893412616285281318332316507197923347157859343668772512741816813980096879982960296724415437338768940752466613076858599039393573943 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (167154828426514747267384174278021075245572340700893412616285281318332316507197923347157859343668772512741816813980096879982960296724415437338768940752466613076858599039393573943 : Int) * 1099511627776 < ((3332565636537 : Int)+1) * 55149304631494841271213299615396014745618326508719602286132039564715589059480903982175997770531337898219875385699953816458772224702918610026295677787570176000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G011082F03LogY * q11EdgeS005G011082F03LogH0)) - ((2 : Rat) * ((q11EdgeS005G011082F03LogY * q11EdgeS005G011082F03LogP6) / ((1 : Rat) - (q11EdgeS005G011082F03LogY ^ 2))))) + ((q11EdgeS005G011082F03LogK : Rat) * L2.lo))) = N3.frac (3332565636537) 1099511627776 := root129_rdn_cert (3332565636537 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (55149304631494841271213299615396014745618326508719602286132039564715589059480903982175997770531337898219875385699953816458772224702918610026295677787570176000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((3332565636550 : Int)-1) * 55149304631494841271213299615396014745618326508719602286132039564715589059480903982175997770531337898219875385699953816458772224702918610026295677787570176000000000000000000000 < (167154828427135759241960671283255781319718742902185879061372587491417939268781884000470464672252966832660013049577154790453321231956056258543766158903810225776001753247125885897 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (167154828427135759241960671283255781319718742902185879061372587491417939268781884000470464672252966832660013049577154790453321231956056258543766158903810225776001753247125885897 : Int) * 1099511627776 ≤ (3332565636550 : Int) * 55149304631494841271213299615396014745618326508719602286132039564715589059480903982175997770531337898219875385699953816458772224702918610026295677787570176000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G011082F03LogY * q11EdgeS005G011082F03LogH0)) + ((2 : Rat) * ((q11EdgeS005G011082F03LogY * q11EdgeS005G011082F03LogP6) / ((1 : Rat) - (q11EdgeS005G011082F03LogY ^ 2))))) + ((q11EdgeS005G011082F03LogUp - q11EdgeS005G011082F03LogDown) / q11EdgeS005G011082F03LogDown)) + ((q11EdgeS005G011082F03LogK : Rat) * L2.hi))) = N3.frac (3332565636550) 1099511627776 := root129_rup_cert (3332565636550 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G011082F03LogPositive.lo = N3.frac (3332565636537) (1099511627776) := by simp only [q11EdgeS005G011082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G011082F03LogPositive.hi = N3.frac (1666282818275) (549755813888) := by simp only [q11EdgeS005G011082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (3332565636537 : Int) * 1099511627776 = (3332565636537 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G011082F03LogY * q11EdgeS005G011082F03LogH0)) - ((2 : Rat) * ((q11EdgeS005G011082F03LogY * q11EdgeS005G011082F03LogP6) / ((1 : Rat) - (q11EdgeS005G011082F03LogY ^ 2))))) + ((q11EdgeS005G011082F03LogK : Rat) * L2.lo))) = q11EdgeS005G011082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (3332565636550 : Int) * 549755813888 = (1666282818275 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G011082F03LogY * q11EdgeS005G011082F03LogH0)) + ((2 : Rat) * ((q11EdgeS005G011082F03LogY * q11EdgeS005G011082F03LogP6) / ((1 : Rat) - (q11EdgeS005G011082F03LogY ^ 2))))) + ((q11EdgeS005G011082F03LogUp - q11EdgeS005G011082F03LogDown) / q11EdgeS005G011082F03LogDown)) + ((q11EdgeS005G011082F03LogK : Rat) * L2.hi))) = q11EdgeS005G011082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G011082F03LogValue : QI := ⟨((3332565636537 : Rat) / 1099511627776), ((1666282818275 : Rat) / 549755813888)⟩
theorem q11EdgeS005G011082F03LogValue_exact : logI q11EdgeS005G011082F03LogArgument = q11EdgeS005G011082F03LogValue := by
  refine q11LogI082_exact q11EdgeS005G011082F03LogArgument q11EdgeS005G011082F03LogK q11EdgeS005G011082F03LogPositive q11EdgeS005G011082F03LogValue q11EdgeS005G011082F03LogK_exact q11EdgeS005G011082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G011082F03LogArgument = N3.frac (11774331146165357795774136629210289762727801) (568343690507555038615793327924970025000000) := by simp only [q11EdgeS005G011082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (568343690507555038615793327924970025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 568343690507555038615793327924970025000000 < (11774331146165357795774136629210289762727801 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G011082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G011082F03LogPositive.lo = N3.frac (3332565636537) (1099511627776) := by simp only [q11EdgeS005G011082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G011082F03LogPositive.hi = N3.frac (1666282818275) (549755813888) := by simp only [q11EdgeS005G011082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G011082F03LogValue.lo = N3.frac (3332565636537) (1099511627776) := by simp only [q11EdgeS005G011082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G011082F03LogValue.hi = N3.frac (1666282818275) (549755813888) := by simp only [q11EdgeS005G011082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3332565636537 : Int) * 1099511627776 = (3332565636537 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G011082F03LogPositive.lo = q11EdgeS005G011082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1666282818275 : Int) * 549755813888 = (1666282818275 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G011082F03LogPositive.hi = q11EdgeS005G011082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G011082F03AtanMagnitude : Rat := ((3324303910822299647349 : Rat) / 850490831612500000000)
def q11EdgeS005G011082F03AtanReduced : Rat := ((850490831612500000000 : Rat) / 3324303910822299647349)
def q11EdgeS005G011082F03AtanRatio : Rat := ((77659415627700352651 : Rat) / 14147706474901698589396)
def q11EdgeS005G011082F03AtanDown : Rat := ((6035425645 : Rat) / 1099511627776)
def q11EdgeS005G011082F03AtanUp : Rat := ((3017712823 : Rat) / 549755813888)
def q11EdgeS005G011082F03AtanIndex : Nat := 1
theorem q11EdgeS005G011082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G011082F03AtanArgument = q11EdgeS005G011082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS005G011082F03AtanArgument = N3.frac (3324303910822299647349) (850490831612500000000) := by simp only [q11EdgeS005G011082F03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (850490831612500000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 850490831612500000000 ≤ (3324303910822299647349 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G011082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G011082F03AtanMagnitude = N3.frac (3324303910822299647349) (850490831612500000000) := by simp only [q11EdgeS005G011082F03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (850490831612500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (850490831612500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3324303910822299647349 : Int) * 850490831612500000000 = (3324303910822299647349 : Int) * 850490831612500000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G011082F03AtanArgument = q11EdgeS005G011082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G011082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS005G011082F03AtanMagnitude = q11EdgeS005G011082F03AtanReduced := by
  have hBridge1 : q11EdgeS005G011082F03AtanMagnitude = N3.frac (3324303910822299647349) (850490831612500000000) := by simp only [q11EdgeS005G011082F03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (850490831612500000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 850490831612500000000 < (3324303910822299647349 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G011082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (850490831612500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (3324303910822299647349 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3324303910822299647349 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 850490831612500000000 * (3324303910822299647349 : Int) = (850490831612500000000 : Int) * 1 * (3324303910822299647349 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G011082F03AtanMagnitude) = N3.frac (850490831612500000000) (3324303910822299647349) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G011082F03AtanReduced = N3.frac (850490831612500000000) (3324303910822299647349) := by simp only [q11EdgeS005G011082F03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (3324303910822299647349 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3324303910822299647349 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (850490831612500000000 : Int) * 3324303910822299647349 = (850490831612500000000 : Int) * 3324303910822299647349 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G011082F03AtanMagnitude) = q11EdgeS005G011082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G011082F03AtanIndex_exact : atIdx q11EdgeS005G011082F03AtanReduced = q11EdgeS005G011082F03AtanIndex := by
  have hBridge1 : q11EdgeS005G011082F03AtanReduced = N3.frac (850490831612500000000) (3324303910822299647349) := by simp only [q11EdgeS005G011082F03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (3324303910822299647349 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 3324303910822299647349 ≤ (850490831612500000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G011082F03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (3324303910822299647349 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (850490831612500000000 : Int) * 8 < (3 : Int) * 3324303910822299647349 := by decide +kernel
  have hBridge25 : q11EdgeS005G011082F03AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G011082F03AtanIndex]
theorem q11EdgeS005G011082F03AtanRatio_exact : (q11EdgeS005G011082F03AtanReduced - (q11EdgeS005G011082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS005G011082F03AtanReduced * ((q11EdgeS005G011082F03AtanIndex : Rat) / 4)) = q11EdgeS005G011082F03AtanRatio := by
  have hBridge1 : q11EdgeS005G011082F03AtanReduced = N3.frac (850490831612500000000) (3324303910822299647349) := by simp only [q11EdgeS005G011082F03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G011082F03AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G011082F03AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G011082F03AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G011082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3324303910822299647349 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (13297215643289198589396 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((850490831612500000000 : Int) * 4 - (1 : Int) * 3324303910822299647349) * (13297215643289198589396 : Int) = (77659415627700352651 : Int) * 3324303910822299647349 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G011082F03AtanReduced - ((q11EdgeS005G011082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (77659415627700352651) (13297215643289198589396) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3324303910822299647349 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3324303910822299647349 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (850490831612500000000 : Int) * (1 : Int) * (3324303910822299647349 : Int) = (212622707903125000000 : Int) * 3324303910822299647349 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G011082F03AtanReduced * ((q11EdgeS005G011082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (212622707903125000000) (3324303910822299647349) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (3324303910822299647349 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3324303910822299647349 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 3324303910822299647349 + (212622707903125000000 : Int) * 1) * (3324303910822299647349 : Int) = (3536926618725424647349 : Int) * 1 * 3324303910822299647349 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G011082F03AtanReduced * ((q11EdgeS005G011082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (3536926618725424647349) (3324303910822299647349) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (13297215643289198589396 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (3324303910822299647349 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (14147706474901698589396 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3536926618725424647349 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (77659415627700352651 : Int) * 3324303910822299647349 * (14147706474901698589396 : Int) = (77659415627700352651 : Int) * 13297215643289198589396 * (3536926618725424647349 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G011082F03AtanReduced - ((q11EdgeS005G011082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G011082F03AtanReduced * ((q11EdgeS005G011082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (77659415627700352651) (14147706474901698589396) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G011082F03AtanRatio = N3.frac (77659415627700352651) (14147706474901698589396) := by simp only [q11EdgeS005G011082F03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (14147706474901698589396 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (14147706474901698589396 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (77659415627700352651 : Int) * 14147706474901698589396 = (77659415627700352651 : Int) * 14147706474901698589396 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G011082F03AtanReduced - ((q11EdgeS005G011082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G011082F03AtanReduced * ((q11EdgeS005G011082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G011082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G011082F03AtanDown_exact : rdn q11EdgeS005G011082F03AtanRatio = q11EdgeS005G011082F03AtanDown := by
  have hBridge1 : q11EdgeS005G011082F03AtanRatio = N3.frac (77659415627700352651) (14147706474901698589396) := by simp only [q11EdgeS005G011082F03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (14147706474901698589396 : Nat) := by decide +kernel
  have hInt3 : (6035425645 : Int) * 14147706474901698589396 ≤ (77659415627700352651 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (77659415627700352651 : Int) * 1099511627776 < ((6035425645 : Int)+1) * 14147706474901698589396 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G011082F03AtanRatio) = N3.frac (6035425645) 1099511627776 := root129_rdn_cert (6035425645 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G011082F03AtanDown = N3.frac (6035425645) (1099511627776) := by simp only [q11EdgeS005G011082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (6035425645 : Int) * 1099511627776 = (6035425645 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G011082F03AtanRatio) = q11EdgeS005G011082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G011082F03AtanUp_exact : rup q11EdgeS005G011082F03AtanRatio = q11EdgeS005G011082F03AtanUp := by
  have hBridge1 : q11EdgeS005G011082F03AtanRatio = N3.frac (77659415627700352651) (14147706474901698589396) := by simp only [q11EdgeS005G011082F03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (14147706474901698589396 : Nat) := by decide +kernel
  have hInt3 : ((6035425646 : Int)-1) * 14147706474901698589396 < (77659415627700352651 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (77659415627700352651 : Int) * 1099511627776 ≤ (6035425646 : Int) * 14147706474901698589396 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G011082F03AtanRatio) = N3.frac (6035425646) 1099511627776 := root129_rup_cert (6035425646 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G011082F03AtanUp = N3.frac (3017712823) (549755813888) := by simp only [q11EdgeS005G011082F03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (6035425646 : Int) * 549755813888 = (3017712823 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G011082F03AtanRatio) = q11EdgeS005G011082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G011082F03AtanH0 : Rat := ((1789481192598053721757504880736603413535448227543982833635764833679761001455028794130441471712877468422567633453658384478793 : Rat) / (693 * 2 ^ 400))
def q11EdgeS005G011082F03AtanH1 : Rat := ((493404085219760647269002511397009444123166552652353788569529664652686772512508953009704808498376991 : Rat) / (693 * 2 ^ 320))
def q11EdgeS005G011082F03AtanH2 : Rat := ((1224398664100551174802860193053765021803381293413113731921567077425813684893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G011082F03AtanH3 : Rat := ((144685271348031836974302651625059726883190174673199 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G011082F03AtanH4 : Rat := ((13297856178496474008773711 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G011082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G011082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G011082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G011082F03AtanP1 : Rat := ((36426362716323666025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G011082F03AtanP2 : Rat := ((1326879900741174848707096607495739300625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G011082F03AtanP3 : Rat := ((48333408545397578218106415285003886537381546641369573765625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G011082F03AtanP4 : Rat := ((1760610270990910018819315108044559172942665960908704964102738412934164125390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G011082F03AtanP5 : Rat := ((64132628333199790812416558849253764838177751354470804228706234842034949293483020925100285166015625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G011082F03AtanP6 : Rat := ((2336118381616311637913819040950563592170946355600671564091419860949900564437118410154019063920138464799488242431640625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G011082F03AtanH6_exact : hsum (-q11EdgeS005G011082F03AtanDown ^ 2) 6 0 = q11EdgeS005G011082F03AtanH6 := by
  have hBridge1 : q11EdgeS005G011082F03AtanDown = N3.frac (6035425645) (1099511627776) := by simp only [q11EdgeS005G011082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6035425645 : Int) * (6035425645 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (36426362716323666025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G011082F03AtanDown * q11EdgeS005G011082F03AtanDown) = N3.frac (36426362716323666025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082F03AtanDown ^ 2) = (q11EdgeS005G011082F03AtanDown * q11EdgeS005G011082F03AtanDown) := pow_two q11EdgeS005G011082F03AtanDown
  have hBridge8 : (q11EdgeS005G011082F03AtanDown ^ 2) = N3.frac (36426362716323666025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G011082F03AtanDown ^ 2)) = N3.frac (-36426362716323666025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (36426362716323666025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G011082F03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G011082F03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G011082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G011082F03AtanH5_exact : hsum (-q11EdgeS005G011082F03AtanDown ^ 2) 5 1 = q11EdgeS005G011082F03AtanH5 := by
  have hBridge1 : q11EdgeS005G011082F03AtanDown = N3.frac (6035425645) (1099511627776) := by simp only [q11EdgeS005G011082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6035425645 : Int) * (6035425645 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (36426362716323666025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G011082F03AtanDown * q11EdgeS005G011082F03AtanDown) = N3.frac (36426362716323666025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082F03AtanDown ^ 2) = (q11EdgeS005G011082F03AtanDown * q11EdgeS005G011082F03AtanDown) := pow_two q11EdgeS005G011082F03AtanDown
  have hBridge8 : (q11EdgeS005G011082F03AtanDown ^ 2) = N3.frac (36426362716323666025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G011082F03AtanDown ^ 2)) = N3.frac (-36426362716323666025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (36426362716323666025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G011082F03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G011082F03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G011082F03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G011082F03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-36426362716323666025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G011082F03AtanDown ^ 2)) * q11EdgeS005G011082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G011082F03AtanDown ^ 2)) * q11EdgeS005G011082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G011082F03AtanDown ^ 2)) * q11EdgeS005G011082F03AtanH6)) = q11EdgeS005G011082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G011082F03AtanDown ^ 2) 5 0 q11EdgeS005G011082F03AtanH6 q11EdgeS005G011082F03AtanH5 q11EdgeS005G011082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_701b607b1cdf50fb : q11EdgeS005G011082F03AtanH4 = N3.frac (13297856178496474008773711) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G011082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082F03AtanH4_exact : hsum (-q11EdgeS005G011082F03AtanDown ^ 2) 4 2 = q11EdgeS005G011082F03AtanH4 := by
  have hBridge1 : q11EdgeS005G011082F03AtanDown = N3.frac (6035425645) (1099511627776) := by simp only [q11EdgeS005G011082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6035425645 : Int) * (6035425645 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (36426362716323666025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G011082F03AtanDown * q11EdgeS005G011082F03AtanDown) = N3.frac (36426362716323666025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082F03AtanDown ^ 2) = (q11EdgeS005G011082F03AtanDown * q11EdgeS005G011082F03AtanDown) := pow_two q11EdgeS005G011082F03AtanDown
  have hBridge8 : (q11EdgeS005G011082F03AtanDown ^ 2) = N3.frac (36426362716323666025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G011082F03AtanDown ^ 2)) = N3.frac (-36426362716323666025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (36426362716323666025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G011082F03AtanH4 = N3.frac (13297856178496474008773711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_701b607b1cdf50fb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G011082F03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G011082F03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-36426362716323666025 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-36426362716323666025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G011082F03AtanDown ^ 2)) * q11EdgeS005G011082F03AtanH5) = N3.frac (-36426362716323666025) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-36426362716323666025 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13297856178496474008773711 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G011082F03AtanDown ^ 2)) * q11EdgeS005G011082F03AtanH5)) = N3.frac (13297856178496474008773711) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13297856178496474008773711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13297856178496474008773711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G011082F03AtanDown ^ 2)) * q11EdgeS005G011082F03AtanH5)) = q11EdgeS005G011082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G011082F03AtanDown ^ 2) 4 1 q11EdgeS005G011082F03AtanH5 q11EdgeS005G011082F03AtanH4 q11EdgeS005G011082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_28d36f52666d1331 : q11EdgeS005G011082F03AtanH3 = N3.frac (144685271348031836974302651625059726883190174673199) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G011082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082F03AtanH3_exact : hsum (-q11EdgeS005G011082F03AtanDown ^ 2) 3 3 = q11EdgeS005G011082F03AtanH3 := by
  have hBridge1 : q11EdgeS005G011082F03AtanDown = N3.frac (6035425645) (1099511627776) := by simp only [q11EdgeS005G011082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6035425645 : Int) * (6035425645 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (36426362716323666025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G011082F03AtanDown * q11EdgeS005G011082F03AtanDown) = N3.frac (36426362716323666025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082F03AtanDown ^ 2) = (q11EdgeS005G011082F03AtanDown * q11EdgeS005G011082F03AtanDown) := pow_two q11EdgeS005G011082F03AtanDown
  have hBridge8 : (q11EdgeS005G011082F03AtanDown ^ 2) = N3.frac (36426362716323666025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G011082F03AtanDown ^ 2)) = N3.frac (-36426362716323666025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (36426362716323666025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G011082F03AtanH3 = N3.frac (144685271348031836974302651625059726883190174673199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_28d36f52666d1331
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G011082F03AtanH4 = N3.frac (13297856178496474008773711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_701b607b1cdf50fb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-36426362716323666025 : Int) * (13297856178496474008773711 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-484392532507418266020973407470294678163868775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G011082F03AtanDown ^ 2)) * q11EdgeS005G011082F03AtanH4) = N3.frac (-484392532507418266020973407470294678163868775) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-484392532507418266020973407470294678163868775 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144685271348031836974302651625059726883190174673199 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G011082F03AtanDown ^ 2)) * q11EdgeS005G011082F03AtanH4)) = N3.frac (144685271348031836974302651625059726883190174673199) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144685271348031836974302651625059726883190174673199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144685271348031836974302651625059726883190174673199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G011082F03AtanDown ^ 2)) * q11EdgeS005G011082F03AtanH4)) = q11EdgeS005G011082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G011082F03AtanDown ^ 2) 3 2 q11EdgeS005G011082F03AtanH4 q11EdgeS005G011082F03AtanH3 q11EdgeS005G011082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_fbe2e4f5ef6ac945 : q11EdgeS005G011082F03AtanH2 = N3.frac (1224398664100551174802860193053765021803381293413113731921567077425813684893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G011082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082F03AtanH2_exact : hsum (-q11EdgeS005G011082F03AtanDown ^ 2) 2 4 = q11EdgeS005G011082F03AtanH2 := by
  have hBridge1 : q11EdgeS005G011082F03AtanDown = N3.frac (6035425645) (1099511627776) := by simp only [q11EdgeS005G011082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6035425645 : Int) * (6035425645 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (36426362716323666025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G011082F03AtanDown * q11EdgeS005G011082F03AtanDown) = N3.frac (36426362716323666025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082F03AtanDown ^ 2) = (q11EdgeS005G011082F03AtanDown * q11EdgeS005G011082F03AtanDown) := pow_two q11EdgeS005G011082F03AtanDown
  have hBridge8 : (q11EdgeS005G011082F03AtanDown ^ 2) = N3.frac (36426362716323666025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G011082F03AtanDown ^ 2)) = N3.frac (-36426362716323666025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (36426362716323666025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G011082F03AtanH2 = N3.frac (1224398664100551174802860193053765021803381293413113731921567077425813684893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_fbe2e4f5ef6ac945
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G011082F03AtanH3 = N3.frac (144685271348031836974302651625059726883190174673199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_28d36f52666d1331
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-36426362716323666025 : Int) * (144685271348031836974302651625059726883190174673199 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-5270358173833119672994992215501933013009424338041211341204013994363975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G011082F03AtanDown ^ 2)) * q11EdgeS005G011082F03AtanH3) = N3.frac (-5270358173833119672994992215501933013009424338041211341204013994363975) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-5270358173833119672994992215501933013009424338041211341204013994363975 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224398664100551174802860193053765021803381293413113731921567077425813684893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G011082F03AtanDown ^ 2)) * q11EdgeS005G011082F03AtanH3)) = N3.frac (1224398664100551174802860193053765021803381293413113731921567077425813684893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224398664100551174802860193053765021803381293413113731921567077425813684893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224398664100551174802860193053765021803381293413113731921567077425813684893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G011082F03AtanDown ^ 2)) * q11EdgeS005G011082F03AtanH3)) = q11EdgeS005G011082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G011082F03AtanDown ^ 2) 2 3 q11EdgeS005G011082F03AtanH3 q11EdgeS005G011082F03AtanH2 q11EdgeS005G011082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_9314bfaa3c529830 : q11EdgeS005G011082F03AtanH1 = N3.frac (493404085219760647269002511397009444123166552652353788569529664652686772512508953009704808498376991) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G011082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082F03AtanH1_exact : hsum (-q11EdgeS005G011082F03AtanDown ^ 2) 1 5 = q11EdgeS005G011082F03AtanH1 := by
  have hBridge1 : q11EdgeS005G011082F03AtanDown = N3.frac (6035425645) (1099511627776) := by simp only [q11EdgeS005G011082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6035425645 : Int) * (6035425645 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (36426362716323666025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G011082F03AtanDown * q11EdgeS005G011082F03AtanDown) = N3.frac (36426362716323666025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082F03AtanDown ^ 2) = (q11EdgeS005G011082F03AtanDown * q11EdgeS005G011082F03AtanDown) := pow_two q11EdgeS005G011082F03AtanDown
  have hBridge8 : (q11EdgeS005G011082F03AtanDown ^ 2) = N3.frac (36426362716323666025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G011082F03AtanDown ^ 2)) = N3.frac (-36426362716323666025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (36426362716323666025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G011082F03AtanH1 = N3.frac (493404085219760647269002511397009444123166552652353788569529664652686772512508953009704808498376991) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9314bfaa3c529830
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G011082F03AtanH2 = N3.frac (1224398664100551174802860193053765021803381293413113731921567077425813684893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_fbe2e4f5ef6ac945
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-36426362716323666025 : Int) * (1224398664100551174802860193053765021803381293413113731921567077425813684893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-8920077969581764247502728157094350058192012033001288236946754245984142819014045599433583972065 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G011082F03AtanDown ^ 2)) * q11EdgeS005G011082F03AtanH2) = N3.frac (-8920077969581764247502728157094350058192012033001288236946754245984142819014045599433583972065) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-8920077969581764247502728157094350058192012033001288236946754245984142819014045599433583972065 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (493404085219760647269002511397009444123166552652353788569529664652686772512508953009704808498376991 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G011082F03AtanDown ^ 2)) * q11EdgeS005G011082F03AtanH2)) = N3.frac (493404085219760647269002511397009444123166552652353788569529664652686772512508953009704808498376991) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (493404085219760647269002511397009444123166552652353788569529664652686772512508953009704808498376991 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (493404085219760647269002511397009444123166552652353788569529664652686772512508953009704808498376991 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G011082F03AtanDown ^ 2)) * q11EdgeS005G011082F03AtanH2)) = q11EdgeS005G011082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G011082F03AtanDown ^ 2) 1 4 q11EdgeS005G011082F03AtanH2 q11EdgeS005G011082F03AtanH1 q11EdgeS005G011082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_0d15fa50c82cd77e : q11EdgeS005G011082F03AtanH0 = N3.frac (1789481192598053721757504880736603413535448227543982833635764833679761001455028794130441471712877468422567633453658384478793) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G011082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082F03AtanH0_exact : hsum (-q11EdgeS005G011082F03AtanDown ^ 2) 0 6 = q11EdgeS005G011082F03AtanH0 := by
  have hBridge1 : q11EdgeS005G011082F03AtanDown = N3.frac (6035425645) (1099511627776) := by simp only [q11EdgeS005G011082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6035425645 : Int) * (6035425645 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (36426362716323666025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G011082F03AtanDown * q11EdgeS005G011082F03AtanDown) = N3.frac (36426362716323666025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082F03AtanDown ^ 2) = (q11EdgeS005G011082F03AtanDown * q11EdgeS005G011082F03AtanDown) := pow_two q11EdgeS005G011082F03AtanDown
  have hBridge8 : (q11EdgeS005G011082F03AtanDown ^ 2) = N3.frac (36426362716323666025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G011082F03AtanDown ^ 2)) = N3.frac (-36426362716323666025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (36426362716323666025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G011082F03AtanH0 = N3.frac (1789481192598053721757504880736603413535448227543982833635764833679761001455028794130441471712877468422567633453658384478793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0d15fa50c82cd77e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G011082F03AtanH1 = N3.frac (493404085219760647269002511397009444123166552652353788569529664652686772512508953009704808498376991) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9314bfaa3c529830
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-36426362716323666025 : Int) * (493404085219760647269002511397009444123166552652353788569529664652686772512508953009704808498376991 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-17972916173930874047105461483815375037886886669060755882100402907800602642153747902758110258048762513264723455628430775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G011082F03AtanDown ^ 2)) * q11EdgeS005G011082F03AtanH1) = N3.frac (-17972916173930874047105461483815375037886886669060755882100402907800602642153747902758110258048762513264723455628430775) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-17972916173930874047105461483815375037886886669060755882100402907800602642153747902758110258048762513264723455628430775 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1789481192598053721757504880736603413535448227543982833635764833679761001455028794130441471712877468422567633453658384478793 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G011082F03AtanDown ^ 2)) * q11EdgeS005G011082F03AtanH1)) = N3.frac (1789481192598053721757504880736603413535448227543982833635764833679761001455028794130441471712877468422567633453658384478793) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1789481192598053721757504880736603413535448227543982833635764833679761001455028794130441471712877468422567633453658384478793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1789481192598053721757504880736603413535448227543982833635764833679761001455028794130441471712877468422567633453658384478793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G011082F03AtanDown ^ 2)) * q11EdgeS005G011082F03AtanH1)) = q11EdgeS005G011082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G011082F03AtanDown ^ 2) 0 5 q11EdgeS005G011082F03AtanH1 q11EdgeS005G011082F03AtanH0 q11EdgeS005G011082F03AtanH1_exact hBridge33
theorem q11EdgeS005G011082F03AtanP0_exact : (q11EdgeS005G011082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G011082F03AtanP0 := by
  have hBridge1 : q11EdgeS005G011082F03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G011082F03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G011082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_c9465992f01f4a80 : q11EdgeS005G011082F03AtanP1 = N3.frac (36426362716323666025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G011082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082F03AtanP1_exact : (q11EdgeS005G011082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G011082F03AtanP1 := by
  have hBridge1 : q11EdgeS005G011082F03AtanP1 = N3.frac (36426362716323666025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c9465992f01f4a80
  have hBridge2 : q11EdgeS005G011082F03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G011082F03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G011082F03AtanDown = N3.frac (6035425645) (1099511627776) := by simp only [q11EdgeS005G011082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6035425645 : Int) * (6035425645 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (36426362716323666025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G011082F03AtanDown * q11EdgeS005G011082F03AtanDown) = N3.frac (36426362716323666025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082F03AtanDown ^ 2) = (q11EdgeS005G011082F03AtanDown * q11EdgeS005G011082F03AtanDown) := pow_two q11EdgeS005G011082F03AtanDown
  have hBridge10 : (q11EdgeS005G011082F03AtanDown ^ 2) = N3.frac (36426362716323666025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (36426362716323666025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (36426362716323666025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G011082F03AtanP0 * (q11EdgeS005G011082F03AtanDown ^ 2)) = N3.frac (36426362716323666025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (36426362716323666025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (36426362716323666025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G011082F03AtanP0 * (q11EdgeS005G011082F03AtanDown ^ 2)) = q11EdgeS005G011082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082F03AtanDown ^ 2) 0 q11EdgeS005G011082F03AtanP0 q11EdgeS005G011082F03AtanP1 q11EdgeS005G011082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_8090602c6d5bd5eb : q11EdgeS005G011082F03AtanP2 = N3.frac (1326879900741174848707096607495739300625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G011082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082F03AtanP2_exact : (q11EdgeS005G011082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G011082F03AtanP2 := by
  have hBridge1 : q11EdgeS005G011082F03AtanP2 = N3.frac (1326879900741174848707096607495739300625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8090602c6d5bd5eb
  have hBridge2 : q11EdgeS005G011082F03AtanP1 = N3.frac (36426362716323666025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c9465992f01f4a80
  have hBridge3 : q11EdgeS005G011082F03AtanDown = N3.frac (6035425645) (1099511627776) := by simp only [q11EdgeS005G011082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6035425645 : Int) * (6035425645 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (36426362716323666025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G011082F03AtanDown * q11EdgeS005G011082F03AtanDown) = N3.frac (36426362716323666025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082F03AtanDown ^ 2) = (q11EdgeS005G011082F03AtanDown * q11EdgeS005G011082F03AtanDown) := pow_two q11EdgeS005G011082F03AtanDown
  have hBridge10 : (q11EdgeS005G011082F03AtanDown ^ 2) = N3.frac (36426362716323666025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (36426362716323666025 : Int) * (36426362716323666025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (1326879900741174848707096607495739300625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G011082F03AtanP1 * (q11EdgeS005G011082F03AtanDown ^ 2)) = N3.frac (1326879900741174848707096607495739300625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1326879900741174848707096607495739300625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (1326879900741174848707096607495739300625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G011082F03AtanP1 * (q11EdgeS005G011082F03AtanDown ^ 2)) = q11EdgeS005G011082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082F03AtanDown ^ 2) 1 q11EdgeS005G011082F03AtanP1 q11EdgeS005G011082F03AtanP2 q11EdgeS005G011082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a96211244c7f11fe : q11EdgeS005G011082F03AtanP3 = N3.frac (48333408545397578218106415285003886537381546641369573765625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G011082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082F03AtanP3_exact : (q11EdgeS005G011082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G011082F03AtanP3 := by
  have hBridge1 : q11EdgeS005G011082F03AtanP3 = N3.frac (48333408545397578218106415285003886537381546641369573765625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a96211244c7f11fe
  have hBridge2 : q11EdgeS005G011082F03AtanP2 = N3.frac (1326879900741174848707096607495739300625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8090602c6d5bd5eb
  have hBridge3 : q11EdgeS005G011082F03AtanDown = N3.frac (6035425645) (1099511627776) := by simp only [q11EdgeS005G011082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6035425645 : Int) * (6035425645 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (36426362716323666025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G011082F03AtanDown * q11EdgeS005G011082F03AtanDown) = N3.frac (36426362716323666025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082F03AtanDown ^ 2) = (q11EdgeS005G011082F03AtanDown * q11EdgeS005G011082F03AtanDown) := pow_two q11EdgeS005G011082F03AtanDown
  have hBridge10 : (q11EdgeS005G011082F03AtanDown ^ 2) = N3.frac (36426362716323666025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1326879900741174848707096607495739300625 : Int) * (36426362716323666025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (48333408545397578218106415285003886537381546641369573765625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G011082F03AtanP2 * (q11EdgeS005G011082F03AtanDown ^ 2)) = N3.frac (48333408545397578218106415285003886537381546641369573765625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (48333408545397578218106415285003886537381546641369573765625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (48333408545397578218106415285003886537381546641369573765625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G011082F03AtanP2 * (q11EdgeS005G011082F03AtanDown ^ 2)) = q11EdgeS005G011082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082F03AtanDown ^ 2) 2 q11EdgeS005G011082F03AtanP2 q11EdgeS005G011082F03AtanP3 q11EdgeS005G011082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_fad81906acdaf005 : q11EdgeS005G011082F03AtanP4 = N3.frac (1760610270990910018819315108044559172942665960908704964102738412934164125390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G011082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082F03AtanP4_exact : (q11EdgeS005G011082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G011082F03AtanP4 := by
  have hBridge1 : q11EdgeS005G011082F03AtanP4 = N3.frac (1760610270990910018819315108044559172942665960908704964102738412934164125390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fad81906acdaf005
  have hBridge2 : q11EdgeS005G011082F03AtanP3 = N3.frac (48333408545397578218106415285003886537381546641369573765625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a96211244c7f11fe
  have hBridge3 : q11EdgeS005G011082F03AtanDown = N3.frac (6035425645) (1099511627776) := by simp only [q11EdgeS005G011082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6035425645 : Int) * (6035425645 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (36426362716323666025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G011082F03AtanDown * q11EdgeS005G011082F03AtanDown) = N3.frac (36426362716323666025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082F03AtanDown ^ 2) = (q11EdgeS005G011082F03AtanDown * q11EdgeS005G011082F03AtanDown) := pow_two q11EdgeS005G011082F03AtanDown
  have hBridge10 : (q11EdgeS005G011082F03AtanDown ^ 2) = N3.frac (36426362716323666025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (48333408545397578218106415285003886537381546641369573765625 : Int) * (36426362716323666025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1760610270990910018819315108044559172942665960908704964102738412934164125390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G011082F03AtanP3 * (q11EdgeS005G011082F03AtanDown ^ 2)) = N3.frac (1760610270990910018819315108044559172942665960908704964102738412934164125390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1760610270990910018819315108044559172942665960908704964102738412934164125390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1760610270990910018819315108044559172942665960908704964102738412934164125390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G011082F03AtanP3 * (q11EdgeS005G011082F03AtanDown ^ 2)) = q11EdgeS005G011082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082F03AtanDown ^ 2) 3 q11EdgeS005G011082F03AtanP3 q11EdgeS005G011082F03AtanP4 q11EdgeS005G011082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b6341ffd009c4b50 : q11EdgeS005G011082F03AtanP5 = N3.frac (64132628333199790812416558849253764838177751354470804228706234842034949293483020925100285166015625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G011082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082F03AtanP5_exact : (q11EdgeS005G011082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G011082F03AtanP5 := by
  have hBridge1 : q11EdgeS005G011082F03AtanP5 = N3.frac (64132628333199790812416558849253764838177751354470804228706234842034949293483020925100285166015625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b6341ffd009c4b50
  have hBridge2 : q11EdgeS005G011082F03AtanP4 = N3.frac (1760610270990910018819315108044559172942665960908704964102738412934164125390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fad81906acdaf005
  have hBridge3 : q11EdgeS005G011082F03AtanDown = N3.frac (6035425645) (1099511627776) := by simp only [q11EdgeS005G011082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6035425645 : Int) * (6035425645 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (36426362716323666025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G011082F03AtanDown * q11EdgeS005G011082F03AtanDown) = N3.frac (36426362716323666025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082F03AtanDown ^ 2) = (q11EdgeS005G011082F03AtanDown * q11EdgeS005G011082F03AtanDown) := pow_two q11EdgeS005G011082F03AtanDown
  have hBridge10 : (q11EdgeS005G011082F03AtanDown ^ 2) = N3.frac (36426362716323666025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1760610270990910018819315108044559172942665960908704964102738412934164125390625 : Int) * (36426362716323666025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (64132628333199790812416558849253764838177751354470804228706234842034949293483020925100285166015625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G011082F03AtanP4 * (q11EdgeS005G011082F03AtanDown ^ 2)) = N3.frac (64132628333199790812416558849253764838177751354470804228706234842034949293483020925100285166015625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (64132628333199790812416558849253764838177751354470804228706234842034949293483020925100285166015625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (64132628333199790812416558849253764838177751354470804228706234842034949293483020925100285166015625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G011082F03AtanP4 * (q11EdgeS005G011082F03AtanDown ^ 2)) = q11EdgeS005G011082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082F03AtanDown ^ 2) 4 q11EdgeS005G011082F03AtanP4 q11EdgeS005G011082F03AtanP5 q11EdgeS005G011082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_3453a8c23926ae6f : q11EdgeS005G011082F03AtanP6 = N3.frac (2336118381616311637913819040950563592170946355600671564091419860949900564437118410154019063920138464799488242431640625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G011082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082F03AtanP6_exact : (q11EdgeS005G011082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G011082F03AtanP6 := by
  have hBridge1 : q11EdgeS005G011082F03AtanP6 = N3.frac (2336118381616311637913819040950563592170946355600671564091419860949900564437118410154019063920138464799488242431640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_3453a8c23926ae6f
  have hBridge2 : q11EdgeS005G011082F03AtanP5 = N3.frac (64132628333199790812416558849253764838177751354470804228706234842034949293483020925100285166015625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b6341ffd009c4b50
  have hBridge3 : q11EdgeS005G011082F03AtanDown = N3.frac (6035425645) (1099511627776) := by simp only [q11EdgeS005G011082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6035425645 : Int) * (6035425645 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (36426362716323666025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G011082F03AtanDown * q11EdgeS005G011082F03AtanDown) = N3.frac (36426362716323666025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082F03AtanDown ^ 2) = (q11EdgeS005G011082F03AtanDown * q11EdgeS005G011082F03AtanDown) := pow_two q11EdgeS005G011082F03AtanDown
  have hBridge10 : (q11EdgeS005G011082F03AtanDown ^ 2) = N3.frac (36426362716323666025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (64132628333199790812416558849253764838177751354470804228706234842034949293483020925100285166015625 : Int) * (36426362716323666025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (2336118381616311637913819040950563592170946355600671564091419860949900564437118410154019063920138464799488242431640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G011082F03AtanP5 * (q11EdgeS005G011082F03AtanDown ^ 2)) = N3.frac (2336118381616311637913819040950563592170946355600671564091419860949900564437118410154019063920138464799488242431640625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2336118381616311637913819040950563592170946355600671564091419860949900564437118410154019063920138464799488242431640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (2336118381616311637913819040950563592170946355600671564091419860949900564437118410154019063920138464799488242431640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G011082F03AtanP5 * (q11EdgeS005G011082F03AtanDown ^ 2)) = q11EdgeS005G011082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082F03AtanDown ^ 2) 5 q11EdgeS005G011082F03AtanP5 q11EdgeS005G011082F03AtanP6 q11EdgeS005G011082F03AtanP5_exact hBridge19
def q11EdgeS005G011082F03AtanSeries : QI := ⟨((169737596267306638371751057602605739889775045205421434575059810690087683828966423709596064612767704888792153162336484440419609302117316334140662489635948197055 : Rat) / (9009 * 2 ^ 520)), ((169737596295430471061547831634664413076147576014261501829472814428586934168128451101098841627221300973841162917883005613561023688231248061084961420702992173889 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS005G011082F03AtanShifted : QI := ⟨((3693144639456831830175241532221654854481407087161311743528232041941549774820009558397886457666754057132882016637798427499900958670913747216304264597289822430129503412641565899 : Rat) / (4295825958251953125 * 2 ^ 520)), ((3693144639470242318662314351050321224925058513051168243557220568456313744609703747801089151393142549458960979706887156051256261889488167562087846770139711813894475823260660533 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G011082F03AtanPositive : QI := ⟨((19468228338990254611310654276815077232004374300880758314330561758216303409574997904807516796306744802027715846290965938358972953570243927845015925208475232329590443908885351627 : Rat) / (4295825958251953125 * 2 ^ 520)), ((19468228339003665099871452035610084457715397791717414416265349605213072306085829524048664663462657577016153260014464843289759102132081319890104603041879825478399008082136167221 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G011082F03AtanValue : QI := ⟨((362929143121 : Rat) / 274877906944), ((725858286243 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_5d8ca0093d872d8c : q11EdgeS005G011082F03AtanSeries.lo = N3.frac (169737596267306638371751057602605739889775045205421434575059810690087683828966423709596064612767704888792153162336484440419609302117316334140662489635948197055) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G011082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cb7016de90fa4a8b : q11EdgeS005G011082F03AtanSeries.hi = N3.frac (169737596295430471061547831634664413076147576014261501829472814428586934168128451101098841627221300973841162917883005613561023688231248061084961420702992173889) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G011082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082F03AtanSeries_exact : atser q11EdgeS005G011082F03AtanRatio = q11EdgeS005G011082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G011082F03AtanRatio q11EdgeS005G011082F03AtanDown q11EdgeS005G011082F03AtanUp q11EdgeS005G011082F03AtanH0 q11EdgeS005G011082F03AtanP6 q11EdgeS005G011082F03AtanSeries
    q11EdgeS005G011082F03AtanDown_exact q11EdgeS005G011082F03AtanUp_exact q11EdgeS005G011082F03AtanH0_exact q11EdgeS005G011082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G011082F03AtanDown = N3.frac (6035425645) (1099511627776) := by simp only [q11EdgeS005G011082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G011082F03AtanUp = N3.frac (3017712823) (549755813888) := by simp only [q11EdgeS005G011082F03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G011082F03AtanH0 = N3.frac (1789481192598053721757504880736603413535448227543982833635764833679761001455028794130441471712877468422567633453658384478793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0d15fa50c82cd77e
  have hBridge7 : q11EdgeS005G011082F03AtanP6 = N3.frac (2336118381616311637913819040950563592170946355600671564091419860949900564437118410154019063920138464799488242431640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_3453a8c23926ae6f
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (6035425645 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G011082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (6035425645 : Int) * (1789481192598053721757504880736603413535448227543982833635764833679761001455028794130441471712877468422567633453658384478793 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (10800280681051477609382939428410362732246384349088749359565063666379989265652563098308291933547442749660242391693169732752577230846485 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G011082F03AtanDown * q11EdgeS005G011082F03AtanH0) = N3.frac (10800280681051477609382939428410362732246384349088749359565063666379989265652563098308291933547442749660242391693169732752577230846485) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (6035425645 : Int) * (2336118381616311637913819040950563592170946355600671564091419860949900564437118410154019063920138464799488242431640625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (14099468790162983809777017739642336681391850858511582537139616553239363926803759442545195058202497922401761121247900987548828125 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G011082F03AtanDown * q11EdgeS005G011082F03AtanP6) = N3.frac (14099468790162983809777017739642336681391850858511582537139616553239363926803759442545195058202497922401761121247900987548828125) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (14099468790162983809777017739642336681391850858511582537139616553239363926803759442545195058202497922401761121247900987548828125 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (14099468790162983809777017739642336681391850858511582537139616553239363926803759442545195058202497922401761121247900987548828125 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G011082F03AtanDown * q11EdgeS005G011082F03AtanP6) / (13 : Rat)) = N3.frac (14099468790162983809777017739642336681391850858511582537139616553239363926803759442545195058202497922401761121247900987548828125) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((10800280681051477609382939428410362732246384349088749359565063666379989265652563098308291933547442749660242391693169732752577230846485 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (14099468790162983809777017739642336681391850858511582537139616553239363926803759442545195058202497922401761121247900987548828125 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (169737596267306638371751057602605739889775045205421434575059810690087683828966423709596064612767704888792153162336484440419609302117316334140662489635948197055 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G011082F03AtanDown * q11EdgeS005G011082F03AtanH0) - ((q11EdgeS005G011082F03AtanDown * q11EdgeS005G011082F03AtanP6) / (13 : Rat))) = N3.frac (169737596267306638371751057602605739889775045205421434575059810690087683828966423709596064612767704888792153162336484440419609302117316334140662489635948197055) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((10800280681051477609382939428410362732246384349088749359565063666379989265652563098308291933547442749660242391693169732752577230846485 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (14099468790162983809777017739642336681391850858511582537139616553239363926803759442545195058202497922401761121247900987548828125 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (169737596267306638371751057622147603632940940765772381162204089330496789118863477106071573155557463291342163749704124791088271422566157248190253258378623978305 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G011082F03AtanDown * q11EdgeS005G011082F03AtanH0) + ((q11EdgeS005G011082F03AtanDown * q11EdgeS005G011082F03AtanP6) / (13 : Rat))) = N3.frac (169737596267306638371751057622147603632940940765772381162204089330496789118863477106071573155557463291342163749704124791088271422566157248190253258378623978305) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((3017712823 : Int) * 1099511627776 - (6035425645 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G011082F03AtanUp - q11EdgeS005G011082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((169737596267306638371751057622147603632940940765772381162204089330496789118863477106071573155557463291342163749704124791088271422566157248190253258378623978305 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (169737596295430471061547831634664413076147576014261501829472814428586934168128451101098841627221300973841162917883005613561023688231248061084961420702992173889 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G011082F03AtanDown * q11EdgeS005G011082F03AtanH0) + ((q11EdgeS005G011082F03AtanDown * q11EdgeS005G011082F03AtanP6) / (13 : Rat))) + (q11EdgeS005G011082F03AtanUp - q11EdgeS005G011082F03AtanDown)) = N3.frac (169737596295430471061547831634664413076147576014261501829472814428586934168128451101098841627221300973841162917883005613561023688231248061084961420702992173889) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G011082F03AtanSeries.lo = N3.frac (169737596267306638371751057602605739889775045205421434575059810690087683828966423709596064612767704888792153162336484440419609302117316334140662489635948197055) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5d8ca0093d872d8c
  have hBridge52 : q11EdgeS005G011082F03AtanSeries.hi = N3.frac (169737596295430471061547831634664413076147576014261501829472814428586934168128451101098841627221300973841162917883005613561023688231248061084961420702992173889) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cb7016de90fa4a8b
  have hInt53 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (169737596267306638371751057602605739889775045205421434575059810690087683828966423709596064612767704888792153162336484440419609302117316334140662489635948197055 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (169737596267306638371751057602605739889775045205421434575059810690087683828966423709596064612767704888792153162336484440419609302117316334140662489635948197055 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G011082F03AtanDown * q11EdgeS005G011082F03AtanH0) - ((q11EdgeS005G011082F03AtanDown * q11EdgeS005G011082F03AtanP6) / (13 : Rat))) = q11EdgeS005G011082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (169737596295430471061547831634664413076147576014261501829472814428586934168128451101098841627221300973841162917883005613561023688231248061084961420702992173889 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (169737596295430471061547831634664413076147576014261501829472814428586934168128451101098841627221300973841162917883005613561023688231248061084961420702992173889 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G011082F03AtanDown * q11EdgeS005G011082F03AtanH0) + ((q11EdgeS005G011082F03AtanDown * q11EdgeS005G011082F03AtanP6) / (13 : Rat))) + (q11EdgeS005G011082F03AtanUp - q11EdgeS005G011082F03AtanDown)) = q11EdgeS005G011082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_f8825c20dc69dfec : q11EdgeS005G011082F03AtanShifted.lo = N3.frac (3693144639456831830175241532221654854481407087161311743528232041941549774820009558397886457666754057132882016637798427499900958670913747216304264597289822430129503412641565899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G011082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2e1fc7c10e4ff6a4 : q11EdgeS005G011082F03AtanShifted.hi = N3.frac (3693144639470242318662314351050321224925058513051168243557220568456313744609703747801089151393142549458960979706887156051256261889488167562087846770139711813894475823260660533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G011082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082F03AtanShifted_exact : atanS q11EdgeS005G011082F03AtanReduced = q11EdgeS005G011082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G011082F03AtanReduced q11EdgeS005G011082F03AtanRatio q11EdgeS005G011082F03AtanIndex q11EdgeS005G011082F03AtanSeries q11EdgeS005G011082F03AtanShifted
    q11EdgeS005G011082F03AtanIndex_exact q11EdgeS005G011082F03AtanRatio_exact q11EdgeS005G011082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G011082F03AtanSeries.lo = N3.frac (169737596267306638371751057602605739889775045205421434575059810690087683828966423709596064612767704888792153162336484440419609302117316334140662489635948197055) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5d8ca0093d872d8c
  have hBridge9 : q11EdgeS005G011082F03AtanSeries.hi = N3.frac (169737596295430471061547831634664413076147576014261501829472814428586934168128451101098841627221300973841162917883005613561023688231248061084961420702992173889) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cb7016de90fa4a8b
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (169737596267306638371751057602605739889775045205421434575059810690087683828966423709596064612767704888792153162336484440419609302117316334140662489635948197055 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (3693144639456831830175241532221654854481407087161311743528232041941549774820009558397886457666754057132882016637798427499900958670913747216304264597289822430129503412641565899 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G011082F03AtanSeries.lo) = N3.frac (3693144639456831830175241532221654854481407087161311743528232041941549774820009558397886457666754057132882016637798427499900958670913747216304264597289822430129503412641565899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (169737596295430471061547831634664413076147576014261501829472814428586934168128451101098841627221300973841162917883005613561023688231248061084961420702992173889 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (3693144639470242318662314351050321224925058513051168243557220568456313744609703747801089151393142549458960979706887156051256261889488167562087846770139711813894475823260660533 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G011082F03AtanSeries.hi) = N3.frac (3693144639470242318662314351050321224925058513051168243557220568456313744609703747801089151393142549458960979706887156051256261889488167562087846770139711813894475823260660533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G011082F03AtanShifted.lo = N3.frac (3693144639456831830175241532221654854481407087161311743528232041941549774820009558397886457666754057132882016637798427499900958670913747216304264597289822430129503412641565899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f8825c20dc69dfec
  have hBridge21 : q11EdgeS005G011082F03AtanShifted.hi = N3.frac (3693144639470242318662314351050321224925058513051168243557220568456313744609703747801089151393142549458960979706887156051256261889488167562087846770139711813894475823260660533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2e1fc7c10e4ff6a4
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (3693144639456831830175241532221654854481407087161311743528232041941549774820009558397886457666754057132882016637798427499900958670913747216304264597289822430129503412641565899 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (3693144639456831830175241532221654854481407087161311743528232041941549774820009558397886457666754057132882016637798427499900958670913747216304264597289822430129503412641565899 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G011082F03AtanSeries.lo) = q11EdgeS005G011082F03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (3693144639470242318662314351050321224925058513051168243557220568456313744609703747801089151393142549458960979706887156051256261889488167562087846770139711813894475823260660533 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (3693144639470242318662314351050321224925058513051168243557220568456313744609703747801089151393142549458960979706887156051256261889488167562087846770139711813894475823260660533 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G011082F03AtanSeries.hi) = q11EdgeS005G011082F03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G011082F03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_5359f5914f20ae50 : q11EdgeS005G011082F03AtanPositive.lo = N3.frac (19468228338990254611310654276815077232004374300880758314330561758216303409574997904807516796306744802027715846290965938358972953570243927845015925208475232329590443908885351627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G011082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f28c462ff348d843 : q11EdgeS005G011082F03AtanPositive.hi = N3.frac (19468228339003665099871452035610084457715397791717414416265349605213072306085829524048664663462657577016153260014464843289759102132081319890104603041879825478399008082136167221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G011082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082F03AtanPositive_exact : atanP q11EdgeS005G011082F03AtanMagnitude = q11EdgeS005G011082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G011082F03AtanMagnitude q11EdgeS005G011082F03AtanReduced q11EdgeS005G011082F03AtanShifted q11EdgeS005G011082F03AtanPositive
    q11EdgeS005G011082F03AtanReduced_exact q11EdgeS005G011082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G011082F03AtanMagnitude = N3.frac (3324303910822299647349) (850490831612500000000) := by simp only [q11EdgeS005G011082F03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (850490831612500000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 850490831612500000000 < (3324303910822299647349 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G011082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G011082F03AtanShifted.lo = N3.frac (3693144639456831830175241532221654854481407087161311743528232041941549774820009558397886457666754057132882016637798427499900958670913747216304264597289822430129503412641565899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f8825c20dc69dfec
  have hBridge24 : q11EdgeS005G011082F03AtanShifted.hi = N3.frac (3693144639470242318662314351050321224925058513051168243557220568456313744609703747801089151393142549458960979706887156051256261889488167562087846770139711813894475823260660533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2e1fc7c10e4ff6a4
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (3693144639470242318662314351050321224925058513051168243557220568456313744609703747801089151393142549458960979706887156051256261889488167562087846770139711813894475823260660533 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (19468228338990254611310654276815077232004374300880758314330561758216303409574997904807516796306744802027715846290965938358972953570243927845015925208475232329590443908885351627 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G011082F03AtanShifted.hi) = N3.frac (19468228338990254611310654276815077232004374300880758314330561758216303409574997904807516796306744802027715846290965938358972953570243927845015925208475232329590443908885351627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (3693144639456831830175241532221654854481407087161311743528232041941549774820009558397886457666754057132882016637798427499900958670913747216304264597289822430129503412641565899 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (19468228339003665099871452035610084457715397791717414416265349605213072306085829524048664663462657577016153260014464843289759102132081319890104603041879825478399008082136167221 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G011082F03AtanShifted.lo) = N3.frac (19468228339003665099871452035610084457715397791717414416265349605213072306085829524048664663462657577016153260014464843289759102132081319890104603041879825478399008082136167221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G011082F03AtanPositive.lo = N3.frac (19468228338990254611310654276815077232004374300880758314330561758216303409574997904807516796306744802027715846290965938358972953570243927845015925208475232329590443908885351627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5359f5914f20ae50
  have hBridge46 : q11EdgeS005G011082F03AtanPositive.hi = N3.frac (19468228339003665099871452035610084457715397791717414416265349605213072306085829524048664663462657577016153260014464843289759102132081319890104603041879825478399008082136167221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f28c462ff348d843
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (19468228338990254611310654276815077232004374300880758314330561758216303409574997904807516796306744802027715846290965938358972953570243927845015925208475232329590443908885351627 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (19468228338990254611310654276815077232004374300880758314330561758216303409574997904807516796306744802027715846290965938358972953570243927845015925208475232329590443908885351627 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G011082F03AtanShifted.hi) = q11EdgeS005G011082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (19468228339003665099871452035610084457715397791717414416265349605213072306085829524048664663462657577016153260014464843289759102132081319890104603041879825478399008082136167221 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (19468228339003665099871452035610084457715397791717414416265349605213072306085829524048664663462657577016153260014464843289759102132081319890104603041879825478399008082136167221 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G011082F03AtanShifted.lo) = q11EdgeS005G011082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G011082F03AtanValue_exact : atanI q11EdgeS005G011082F03AtanArgument = q11EdgeS005G011082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G011082F03AtanArgument q11EdgeS005G011082F03AtanMagnitude q11EdgeS005G011082F03AtanPositive q11EdgeS005G011082F03AtanValue
    q11EdgeS005G011082F03AtanMagnitude_exact q11EdgeS005G011082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G011082F03AtanArgument = N3.frac (3324303910822299647349) (850490831612500000000) := by simp only [q11EdgeS005G011082F03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (850490831612500000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 850490831612500000000 ≤ (3324303910822299647349 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G011082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G011082F03AtanPositive.lo = N3.frac (19468228338990254611310654276815077232004374300880758314330561758216303409574997904807516796306744802027715846290965938358972953570243927845015925208475232329590443908885351627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5359f5914f20ae50
  have hBridge10 : q11EdgeS005G011082F03AtanPositive.hi = N3.frac (19468228339003665099871452035610084457715397791717414416265349605213072306085829524048664663462657577016153260014464843289759102132081319890104603041879825478399008082136167221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f28c462ff348d843
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1451716572484 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (19468228338990254611310654276815077232004374300880758314330561758216303409574997904807516796306744802027715846290965938358972953570243927845015925208475232329590443908885351627 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 13025028681569360205049687519753236219294360664599002868344556839316939217143043101091991845872019536886627810948319008334078267642734475361662124587356585672957197164899991552 rfl
  have hInt13 : (19468228338990254611310654276815077232004374300880758314330561758216303409574997904807516796306744802027715846290965938358972953570243927845015925208475232329590443908885351627 : Int) * 1099511627776 < ((1451716572484 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1719959311698810848424725469606684161865503431801982475882929128272095468761813431379698285010015738999541257704275331526940864468206277647056227938987606327042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS005G011082F03AtanPositive.lo) = N3.frac (1451716572484) 1099511627776 := root129_rdn_cert (1451716572484 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1451716572486 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (19468228339003665099871452035610084457715397791717414416265349605213072306085829524048664663462657577016153260014464843289759102132081319890104603041879825478399008082136167221 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 13025028795055360465406289573602593234920067335239586176756873286839665018522519863928564525600024602824300884897875489052651456449919473227276933102534182813317128443444330495 rfl
  have hInt17 : (19468228339003665099871452035610084457715397791717414416265349605213072306085829524048664663462657577016153260014464843289759102132081319890104603041879825478399008082136167221 : Int) * 1099511627776 ≤ (1451716572486 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1719959198212810588068123415757327146239796761161399167470612680749369667382336668543125605282010673061868183754718850808367675661021279781441419423810009186682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS005G011082F03AtanPositive.hi) = N3.frac (1451716572486) 1099511627776 := root129_rup_cert (1451716572486 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G011082F03AtanValue.lo = N3.frac (362929143121) (274877906944) := by simp only [q11EdgeS005G011082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G011082F03AtanValue.hi = N3.frac (725858286243) (549755813888) := by simp only [q11EdgeS005G011082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1451716572484 : Int) * 274877906944 = (362929143121 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G011082F03AtanPositive.lo) = q11EdgeS005G011082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1451716572486 : Int) * 549755813888 = (725858286243 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G011082F03AtanPositive.hi) = q11EdgeS005G011082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G011082F03 : EV := ⟨⟨((2068477492865 : Rat) / 549755813888), ((2068477492881 : Rat) / 549755813888)⟩, ⟨((3332565636537 : Rat) / 2199023255552), ((1666282818275 : Rat) / 1099511627776)⟩, ⟨((362929143121 : Rat) / 274877906944), ((725858286243 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS005G011082F03AtU_exact : edge q11EdgeS005G011082F03U q11EdgeS005G011082Y = q11EdgeS005G011082F03 := by
  refine q11Edge082_exact q11EdgeS005G011082F03U q11EdgeS005G011082Y q11EdgeS005G011082F03LogArgument q11EdgeS005G011082F03AtanArgument q11EdgeS005G011082F03LogValue q11EdgeS005G011082F03AtanValue q11EdgeS005G011082F03
    q11EdgeS005G011082F03LogArgument_exact q11EdgeS005G011082F03AtanArgument_exact q11EdgeS005G011082F03LogValue_exact q11EdgeS005G011082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G011082F03U = N3.frac (3324303910822299647349) (753885727751597005000) := by simp only [q11EdgeS005G011082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 753885727751597005000 ≤ (3324303910822299647349 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G011082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (150777145550319401 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 150777145550319401 ≤ (170098166322500000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G011082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G011082F03LogValue.lo = N3.frac (3332565636537) (1099511627776) := by simp only [q11EdgeS005G011082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G011082F03LogValue.hi = N3.frac (1666282818275) (549755813888) := by simp only [q11EdgeS005G011082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (3332565636537 : Int) * (2199023255552 : Int) = (3332565636537 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082F03LogValue.lo) = N3.frac (3332565636537) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (1666282818275 : Int) * (1099511627776 : Int) = (1666282818275 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082F03LogValue.hi) = N3.frac (1666282818275) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G011082F03AtanValue.lo = N3.frac (362929143121) (274877906944) := by simp only [q11EdgeS005G011082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G011082F03AtanValue.hi = N3.frac (725858286243) (549755813888) := by simp only [q11EdgeS005G011082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((3332565636537 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1133542380985 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082F03LogValue.lo) - (1 : Rat)) = N3.frac (1133542380985) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (753885727751597005000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (331562449470901119820446564352000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (3324303910822299647349 : Int) * (1133542380985 : Int) * (331562449470901119820446564352000 : Int) = (753647874038251330297822260651753 : Int) * 753885727751597005000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G011082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082F03LogValue.lo) - (1 : Rat))) = N3.frac (753647874038251330297822260651753) (331562449470901119820446564352000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (150777145550319401 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (1295165818245707499298619392 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (170098166322500000 : Int) * (362929143121 : Int) * (1295165818245707499298619392 : Int) = (1929174429683695773203828125 : Int) * 150777145550319401 * 274877906944 := by decide +kernel
  have hBridge52 : (q11EdgeS005G011082Y * q11EdgeS005G011082F03AtanValue.lo) = N3.frac (1929174429683695773203828125) (1295165818245707499298619392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (331562449470901119820446564352000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1295165818245707499298619392 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (331562449470901119820446564352000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((753647874038251330297822260651753 : Int) * 1295165818245707499298619392 + (1929174429683695773203828125 : Int) * 331562449470901119820446564352000) * (331562449470901119820446564352000 : Int) = (1247516528037277448238002260651753 : Int) * 331562449470901119820446564352000 * 1295165818245707499298619392 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G011082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G011082Y * q11EdgeS005G011082F03AtanValue.lo)) = N3.frac (1247516528037277448238002260651753) (331562449470901119820446564352000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((1666282818275 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (566771190499 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082F03LogValue.hi) - (1 : Rat)) = N3.frac (566771190499) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (753885727751597005000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (828906123677252799551116410880000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (3324303910822299647349 : Int) * (566771190499 : Int) * (828906123677252799551116410880000 : Int) = (1884119685117236301164900599337151 : Int) * 753885727751597005000 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G011082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082F03LogValue.hi) - (1 : Rat))) = N3.frac (1884119685117236301164900599337151) (828906123677252799551116410880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (150777145550319401 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (2590331636491414998597238784 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (170098166322500000 : Int) * (725858286243 : Int) * (2590331636491414998597238784 : Int) = (3858348859372707114105234375 : Int) * 150777145550319401 * 549755813888 := by decide +kernel
  have hBridge72 : (q11EdgeS005G011082Y * q11EdgeS005G011082F03AtanValue.hi) = N3.frac (3858348859372707114105234375) (2590331636491414998597238784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (828906123677252799551116410880000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (2590331636491414998597238784 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (828906123677252799551116410880000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((1884119685117236301164900599337151 : Int) * 2590331636491414998597238784 + (3858348859372707114105234375 : Int) * 828906123677252799551116410880000) * (828906123677252799551116410880000 : Int) = (3118791320116502577678575599337151 : Int) * 828906123677252799551116410880000 * 2590331636491414998597238784 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G011082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G011082Y * q11EdgeS005G011082F03AtanValue.hi)) = N3.frac (3118791320116502577678575599337151) (828906123677252799551116410880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (331562449470901119820446564352000 : Nat) := by decide +kernel
  have hInt79 : (4136954985730 : Int) * 331562449470901119820446564352000 ≤ (1247516528037277448238002260651753 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (1247516528037277448238002260651753 : Int) * 1099511627776 < ((4136954985730 : Int)+1) * 331562449470901119820446564352000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G011082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G011082Y * q11EdgeS005G011082F03AtanValue.lo))) = N3.frac (4136954985730) 1099511627776 := root129_rdn_cert (4136954985730 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (828906123677252799551116410880000 : Nat) := by decide +kernel
  have hInt83 : ((4136954985762 : Int)-1) * 828906123677252799551116410880000 < (3118791320116502577678575599337151 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (3118791320116502577678575599337151 : Int) * 1099511627776 ≤ (4136954985762 : Int) * 828906123677252799551116410880000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G011082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G011082Y * q11EdgeS005G011082F03AtanValue.hi))) = N3.frac (4136954985762) 1099511627776 := root129_rup_cert (4136954985762 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G011082F03.g.lo = N3.frac (2068477492865) (549755813888) := by simp only [q11EdgeS005G011082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (4136954985730 : Int) * 549755813888 = (2068477492865 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G011082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G011082Y * q11EdgeS005G011082F03AtanValue.lo))) = q11EdgeS005G011082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G011082F03.g.hi = N3.frac (2068477492881) (549755813888) := by simp only [q11EdgeS005G011082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (4136954985762 : Int) * 549755813888 = (2068477492881 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G011082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G011082Y * q11EdgeS005G011082F03AtanValue.hi))) = q11EdgeS005G011082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G011082F03.l.lo = N3.frac (3332565636537) (2199023255552) := by simp only [q11EdgeS005G011082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (3332565636537 : Int) * 2199023255552 = (3332565636537 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082F03LogValue.lo) = q11EdgeS005G011082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G011082F03.l.hi = N3.frac (1666282818275) (1099511627776) := by simp only [q11EdgeS005G011082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1666282818275 : Int) * 1099511627776 = (1666282818275 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082F03LogValue.hi) = q11EdgeS005G011082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G011082F03.a.lo = N3.frac (362929143121) (274877906944) := by simp only [q11EdgeS005G011082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (362929143121 : Int) * 274877906944 = (362929143121 : Int) * 274877906944 := by decide +kernel
  have hBridge110 : q11EdgeS005G011082F03AtanValue.lo = q11EdgeS005G011082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G011082F03.a.hi = N3.frac (725858286243) (549755813888) := by simp only [q11EdgeS005G011082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (725858286243 : Int) * 549755813888 = (725858286243 : Int) * 549755813888 := by decide +kernel
  have hBridge115 : q11EdgeS005G011082F03AtanValue.hi = q11EdgeS005G011082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G011082F03_exact : edge (q11EdgeS005G011082X + frequencyEdge 3) q11EdgeS005G011082Y = q11EdgeS005G011082F03 := by
  rw [q11EdgeS005G011082F03U_exact]
  exact q11EdgeS005G011082F03AtU_exact

end Li2Lean.P0.Q11Data
end
