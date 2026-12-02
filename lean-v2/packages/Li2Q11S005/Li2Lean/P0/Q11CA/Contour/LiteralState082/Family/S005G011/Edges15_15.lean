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

def q11EdgeS005G011082E2U : Rat := ((-822067591811483880151 : Rat) / 753885727751597005000)
def q11EdgeS005G011082E2LogArgument : Rat := ((1399129780163654307990792910226922531782801 : Rat) / 568343690507555038615793327924970025000000)
def q11EdgeS005G011082E2AtanArgument : Rat := ((-822067591811483880151 : Rat) / 850490831612500000000)
theorem q11EdgeS005G011082E2U_exact : q11EdgeS005G011082X - 2 = q11EdgeS005G011082E2U := by
  have hBridge1 : q11EdgeS005G011082X = N3.frac (685703863691710129849) (753885727751597005000) := by simp only [q11EdgeS005G011082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (753885727751597005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (753885727751597005000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((685703863691710129849 : Int) * 1 - (2 : Int) * 753885727751597005000) * (753885727751597005000 : Int) = (-822067591811483880151 : Int) * 753885727751597005000 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G011082X - (2 : Rat)) = N3.frac (-822067591811483880151) (753885727751597005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G011082E2U = N3.frac (-822067591811483880151) (753885727751597005000) := by simp only [q11EdgeS005G011082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (753885727751597005000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (753885727751597005000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-822067591811483880151 : Int) * 753885727751597005000 = (-822067591811483880151 : Int) * 753885727751597005000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G011082X - (2 : Rat)) = q11EdgeS005G011082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G011082E2LogArgument_exact : q11EdgeS005G011082E2U ^ 2 + q11EdgeS005G011082Y ^ 2 = q11EdgeS005G011082E2LogArgument := by
  have hBridge1 : q11EdgeS005G011082E2U = N3.frac (-822067591811483880151) (753885727751597005000) := by simp only [q11EdgeS005G011082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (753885727751597005000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (753885727751597005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (568343690507555038615793327924970025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-822067591811483880151 : Int) * (-822067591811483880151 : Int) * (568343690507555038615793327924970025000000 : Int) = (675795125506732478640636660226922531782801 : Int) * 753885727751597005000 * 753885727751597005000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G011082E2U * q11EdgeS005G011082E2U) = N3.frac (675795125506732478640636660226922531782801) (568343690507555038615793327924970025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082E2U ^ 2) = (q11EdgeS005G011082E2U * q11EdgeS005G011082E2U) := pow_two q11EdgeS005G011082E2U
  have hBridge8 : (q11EdgeS005G011082E2U ^ 2) = N3.frac (675795125506732478640636660226922531782801) (568343690507555038615793327924970025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((675795125506732478640636660226922531782801 : Int) * 22733747620302201544631733116998801 + (28933386186276873174006250000000000 : Int) * 568343690507555038615793327924970025000000) * (568343690507555038615793327924970025000000 : Int) = (1399129780163654307990792910226922531782801 : Int) * 568343690507555038615793327924970025000000 * 22733747620302201544631733116998801 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G011082E2U ^ 2) + (q11EdgeS005G011082Y ^ 2)) = N3.frac (1399129780163654307990792910226922531782801) (568343690507555038615793327924970025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G011082E2LogArgument = N3.frac (1399129780163654307990792910226922531782801) (568343690507555038615793327924970025000000) := by simp only [q11EdgeS005G011082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (568343690507555038615793327924970025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (568343690507555038615793327924970025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1399129780163654307990792910226922531782801 : Int) * 568343690507555038615793327924970025000000 = (1399129780163654307990792910226922531782801 : Int) * 568343690507555038615793327924970025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G011082E2U ^ 2) + (q11EdgeS005G011082Y ^ 2)) = q11EdgeS005G011082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G011082E2AtanArgument_exact : q11EdgeS005G011082E2U / q11EdgeS005G011082Y = q11EdgeS005G011082E2AtanArgument := by
  have hBridge1 : q11EdgeS005G011082E2U = N3.frac (-822067591811483880151) (753885727751597005000) := by simp only [q11EdgeS005G011082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G011082Y = N3.frac (170098166322500000) (150777145550319401) := by simp only [q11EdgeS005G011082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (753885727751597005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (150777145550319401 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (850490831612500000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (170098166322500000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-822067591811483880151 : Int) * 150777145550319401 * (850490831612500000000 : Int) = (-822067591811483880151 : Int) * 753885727751597005000 * (170098166322500000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G011082E2U / q11EdgeS005G011082Y) = N3.frac (-822067591811483880151) (850490831612500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G011082E2AtanArgument = N3.frac (-822067591811483880151) (850490831612500000000) := by simp only [q11EdgeS005G011082E2AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (850490831612500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (850490831612500000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-822067591811483880151 : Int) * 850490831612500000000 = (-822067591811483880151 : Int) * 850490831612500000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G011082E2U / q11EdgeS005G011082Y) = q11EdgeS005G011082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G011082E2LogK : Int := 1
def q11EdgeS005G011082E2LogDown : Rat := ((1353370757651 : Rat) / 1099511627776)
def q11EdgeS005G011082E2LogUp : Rat := ((338342689413 : Rat) / 274877906944)
def q11EdgeS005G011082E2LogY : Rat := ((253859129875 : Rat) / 2452882385427)
theorem q11EdgeS005G011082E2LogK_exact : logRed q11EdgeS005G011082E2LogArgument = q11EdgeS005G011082E2LogK := by
  have hBridge1 : q11EdgeS005G011082E2LogArgument = N3.frac (1399129780163654307990792910226922531782801) (568343690507555038615793327924970025000000) := by simp only [q11EdgeS005G011082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (568343690507555038615793327924970025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (216026506581213306133809797027768917057201 : Int) * 1399129780163654307990792910226922531782801 + (-531806939551970572323657880186288309366681 : Int) * 568343690507555038615793327924970025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G011082E2LogArgument.num = (1399129780163654307990792910226922531782801 : Int) ∧ q11EdgeS005G011082E2LogArgument.den = (568343690507555038615793327924970025000000 : Nat) := N3.canonical hInt2 (216026506581213306133809797027768917057201) (-531806939551970572323657880186288309366681) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 1399129780163654307990792910226922531782801 := by decide +kernel
  have hInt6 : (1399129780163654307990792910226922531782801 : Nat) < 2 ^ (140 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 1399129780163654307990792910226922531782801 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 568343690507555038615793327924970025000000 := by decide +kernel
  have hInt9 : (568343690507555038615793327924970025000000 : Nat) < 2 ^ (138 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 568343690507555038615793327924970025000000 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (568343690507555038615793327924970025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2273374762030220154463173311699880100000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1399129780163654307990792910226922531782801 : Int) * 1 * (2273374762030220154463173311699880100000000 : Int) = (1399129780163654307990792910226922531782801 : Int) * 568343690507555038615793327924970025000000 * (4 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G011082E2LogArgument / pow2z (2 : Int)) = N3.frac (1399129780163654307990792910226922531782801) (2273374762030220154463173311699880100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (2273374762030220154463173311699880100000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (1399129780163654307990792910226922531782801 : Int) * 3 ≤ (4 : Int) * 2273374762030220154463173311699880100000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G011082E2LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (2273374762030220154463173311699880100000000 : Int) := by decide +kernel
  have hInt44 : 0 < (3 : Int) := by decide +kernel
  have hInt45 : (1399129780163654307990792910226922531782801 : Int) * 3 < (2 : Int) * 2273374762030220154463173311699880100000000 := by decide +kernel
  have hBridge46 : (q11EdgeS005G011082E2LogArgument / pow2z (2 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (140 : Int) - 138 = 2 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G011082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G011082E2LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1399129780163654307990792910226922531782801 : Int) - (Nat.log2 568343690507555038615793327924970025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS005G011082E2LogArgument 2 he hBridge42 hBridge46
theorem q11EdgeS005G011082E2LogDown_exact : rdn (q11EdgeS005G011082E2LogArgument / pow2z q11EdgeS005G011082E2LogK) = q11EdgeS005G011082E2LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G011082E2LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G011082E2LogK]
  have hBridge8 : pow2z q11EdgeS005G011082E2LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082E2LogArgument = N3.frac (1399129780163654307990792910226922531782801) (568343690507555038615793327924970025000000) := by simp only [q11EdgeS005G011082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (568343690507555038615793327924970025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1136687381015110077231586655849940050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1399129780163654307990792910226922531782801 : Int) * 1 * (1136687381015110077231586655849940050000000 : Int) = (1399129780163654307990792910226922531782801 : Int) * 568343690507555038615793327924970025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G011082E2LogArgument / pow2z q11EdgeS005G011082E2LogK) = N3.frac (1399129780163654307990792910226922531782801) (1136687381015110077231586655849940050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1136687381015110077231586655849940050000000 : Nat) := by decide +kernel
  have hInt17 : (1353370757651 : Int) * 1136687381015110077231586655849940050000000 ≤ (1399129780163654307990792910226922531782801 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (1399129780163654307990792910226922531782801 : Int) * 1099511627776 < ((1353370757651 : Int)+1) * 1136687381015110077231586655849940050000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G011082E2LogArgument / pow2z q11EdgeS005G011082E2LogK)) = N3.frac (1353370757651) 1099511627776 := root129_rdn_cert (1353370757651 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G011082E2LogDown = N3.frac (1353370757651) (1099511627776) := by simp only [q11EdgeS005G011082E2LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1353370757651 : Int) * 1099511627776 = (1353370757651 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G011082E2LogArgument / pow2z q11EdgeS005G011082E2LogK)) = q11EdgeS005G011082E2LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G011082E2LogUp_exact : rup (q11EdgeS005G011082E2LogArgument / pow2z q11EdgeS005G011082E2LogK) = q11EdgeS005G011082E2LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G011082E2LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G011082E2LogK]
  have hBridge8 : pow2z q11EdgeS005G011082E2LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082E2LogArgument = N3.frac (1399129780163654307990792910226922531782801) (568343690507555038615793327924970025000000) := by simp only [q11EdgeS005G011082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (568343690507555038615793327924970025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1136687381015110077231586655849940050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1399129780163654307990792910226922531782801 : Int) * 1 * (1136687381015110077231586655849940050000000 : Int) = (1399129780163654307990792910226922531782801 : Int) * 568343690507555038615793327924970025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G011082E2LogArgument / pow2z q11EdgeS005G011082E2LogK) = N3.frac (1399129780163654307990792910226922531782801) (1136687381015110077231586655849940050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1136687381015110077231586655849940050000000 : Nat) := by decide +kernel
  have hInt17 : ((1353370757652 : Int)-1) * 1136687381015110077231586655849940050000000 < (1399129780163654307990792910226922531782801 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (1399129780163654307990792910226922531782801 : Int) * 1099511627776 ≤ (1353370757652 : Int) * 1136687381015110077231586655849940050000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G011082E2LogArgument / pow2z q11EdgeS005G011082E2LogK)) = N3.frac (1353370757652) 1099511627776 := root129_rup_cert (1353370757652 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G011082E2LogUp = N3.frac (338342689413) (274877906944) := by simp only [q11EdgeS005G011082E2LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1353370757652 : Int) * 274877906944 = (338342689413 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G011082E2LogArgument / pow2z q11EdgeS005G011082E2LogK)) = q11EdgeS005G011082E2LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G011082E2LogY_exact : logCoordinate q11EdgeS005G011082E2LogDown = q11EdgeS005G011082E2LogY := by
  have hBridge1 : q11EdgeS005G011082E2LogDown = N3.frac (1353370757651) (1099511627776) := by simp only [q11EdgeS005G011082E2LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1353370757651 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (253859129875 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G011082E2LogDown - (1 : Rat)) = N3.frac (253859129875) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1353370757651 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2452882385427 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G011082E2LogDown + (1 : Rat)) = N3.frac (2452882385427) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2452882385427 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2452882385427 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (253859129875 : Int) * 1099511627776 * (2452882385427 : Int) = (253859129875 : Int) * 1099511627776 * (2452882385427 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G011082E2LogDown - (1 : Rat)) / (q11EdgeS005G011082E2LogDown + (1 : Rat))) = N3.frac (253859129875) (2452882385427) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G011082E2LogDown = ((q11EdgeS005G011082E2LogDown - (1 : Rat)) / (q11EdgeS005G011082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G011082E2LogDown = N3.frac (253859129875) (2452882385427) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G011082E2LogY = N3.frac (253859129875) (2452882385427) := by simp only [q11EdgeS005G011082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2452882385427 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2452882385427 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (253859129875 : Int) * 2452882385427 = (253859129875 : Int) * 2452882385427 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G011082E2LogDown = q11EdgeS005G011082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G011082E2LogH0 : Rat := ((203092807627740349803807856252797352663341893398027331463444460428323409414517400325074856982083990470952054348152729395356116 : Rat) / 202365612264411141769054324972152620407572306712845537186387376839129815416801054433245584938610015083487959646616023238277991)
def q11EdgeS005G011082E2LogH1 : Rat := ((11284063640511535983815399815224918763663083706330772266499694535791761275341488443885108524448238693 : Rat) / 33634367595379736450563386403818973405328991786447088523780002703582680610403741709013826943298816079)
def q11EdgeS005G011082E2LogH2 : Rat := ((5633360714023929622686581226034441942319340440568680748673045709901027609376 : Rat) / 27951159065083915994744821439791624486263229370491064720347984498539295468755)
def q11EdgeS005G011082E2LogH3 : Rat := ((133848285688159062045230220998262221041380682904717 : Rat) / 929129754993750358311232065936500439572776589895519)
def q11EdgeS005G011082E2LogH4 : Rat := ((2472701929055799135530972 : Rat) / 22060983988039515867231873)
def q11EdgeS005G011082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G011082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G011082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G011082E2LogP1 : Rat := ((64444457820892117515625 : Rat) / 6016631996738049781972329)
def q11EdgeS005G011082E2LogP2 : Rat := ((4153088143828743211613152880536684922119140625 : Rat) / 36199860584172091882255794776746770372965321684241)
def q11EdgeS005G011082E2LogP3 : Rat := ((267643513711418577881459306036368300022494642791855261844635009765625 : Rat) / 217801239468186358400608998232142528464388800289540764054659619469137367289)
def q11EdgeS005G011082E2LogP4 : Rat := ((17248141130410875661171465572801286348635462512289256013833978010317528038084506988525390625 : Rat) / 1310429906313496225346625444304635327480350329342094358069350754685039504301444482169369880907746081)
def q11EdgeS005G011082E2LogP5 : Rat := ((1111547103567558164630040654424299704480327579578565087247941444475156619550779717948246990890242159366607666015625 : Rat) / 7884374503808226302690428245668283911983336625175800150118988708018044756498742380516061750854935652603426999218806100192649)
def q11EdgeS005G011082E2LogP6 : Rat := ((71633050431794304301432125423109415304288691138924942663254381270447097696374661486893715052875763416723950491301366128027439117431640625 : Rat) / 47437379913878259104299862531442404537431363503438900007822634772539717151369599388434716702862549924280683210070215892122238321449475168854087209521)
theorem q11EdgeS005G011082E2LogH6_exact : hsum (q11EdgeS005G011082E2LogY ^ 2) 6 0 = q11EdgeS005G011082E2LogH6 := by
  have hBridge1 : q11EdgeS005G011082E2LogY = N3.frac (253859129875) (2452882385427) := by simp only [q11EdgeS005G011082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2452882385427 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2452882385427 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6016631996738049781972329 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (253859129875 : Int) * (253859129875 : Int) * (6016631996738049781972329 : Int) = (64444457820892117515625 : Int) * 2452882385427 * 2452882385427 := by decide +kernel
  have hBridge6 : (q11EdgeS005G011082E2LogY * q11EdgeS005G011082E2LogY) = N3.frac (64444457820892117515625) (6016631996738049781972329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082E2LogY ^ 2) = (q11EdgeS005G011082E2LogY * q11EdgeS005G011082E2LogY) := pow_two q11EdgeS005G011082E2LogY
  have hBridge8 : (q11EdgeS005G011082E2LogY ^ 2) = N3.frac (64444457820892117515625) (6016631996738049781972329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082E2LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G011082E2LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G011082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G011082E2LogH5_exact : hsum (q11EdgeS005G011082E2LogY ^ 2) 5 1 = q11EdgeS005G011082E2LogH5 := by
  have hBridge1 : q11EdgeS005G011082E2LogY = N3.frac (253859129875) (2452882385427) := by simp only [q11EdgeS005G011082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2452882385427 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2452882385427 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6016631996738049781972329 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (253859129875 : Int) * (253859129875 : Int) * (6016631996738049781972329 : Int) = (64444457820892117515625 : Int) * 2452882385427 * 2452882385427 := by decide +kernel
  have hBridge6 : (q11EdgeS005G011082E2LogY * q11EdgeS005G011082E2LogY) = N3.frac (64444457820892117515625) (6016631996738049781972329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082E2LogY ^ 2) = (q11EdgeS005G011082E2LogY * q11EdgeS005G011082E2LogY) := pow_two q11EdgeS005G011082E2LogY
  have hBridge8 : (q11EdgeS005G011082E2LogY ^ 2) = N3.frac (64444457820892117515625) (6016631996738049781972329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082E2LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G011082E2LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G011082E2LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G011082E2LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6016631996738049781972329 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (64444457820892117515625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6016631996738049781972329 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G011082E2LogY ^ 2) * q11EdgeS005G011082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G011082E2LogY ^ 2) * q11EdgeS005G011082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G011082E2LogY ^ 2) * q11EdgeS005G011082E2LogH6)) = q11EdgeS005G011082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G011082E2LogY ^ 2) 5 0 q11EdgeS005G011082E2LogH6 q11EdgeS005G011082E2LogH5 q11EdgeS005G011082E2LogH6_exact hBridge32
theorem q11EdgeS005G011082E2LogH4_exact : hsum (q11EdgeS005G011082E2LogY ^ 2) 4 2 = q11EdgeS005G011082E2LogH4 := by
  have hBridge1 : q11EdgeS005G011082E2LogY = N3.frac (253859129875) (2452882385427) := by simp only [q11EdgeS005G011082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2452882385427 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2452882385427 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6016631996738049781972329 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (253859129875 : Int) * (253859129875 : Int) * (6016631996738049781972329 : Int) = (64444457820892117515625 : Int) * 2452882385427 * 2452882385427 := by decide +kernel
  have hBridge6 : (q11EdgeS005G011082E2LogY * q11EdgeS005G011082E2LogY) = N3.frac (64444457820892117515625) (6016631996738049781972329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082E2LogY ^ 2) = (q11EdgeS005G011082E2LogY * q11EdgeS005G011082E2LogY) := pow_two q11EdgeS005G011082E2LogY
  have hBridge8 : (q11EdgeS005G011082E2LogY ^ 2) = N3.frac (64444457820892117515625) (6016631996738049781972329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082E2LogH4 = N3.frac (2472701929055799135530972) (22060983988039515867231873) := by simp only [q11EdgeS005G011082E2LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G011082E2LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G011082E2LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6016631996738049781972329 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (66182951964118547601695619 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (64444457820892117515625 : Int) * (1 : Int) * (66182951964118547601695619 : Int) = (64444457820892117515625 : Int) * 6016631996738049781972329 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G011082E2LogY ^ 2) * q11EdgeS005G011082E2LogH5) = N3.frac (64444457820892117515625) (66182951964118547601695619) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (66182951964118547601695619 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (22060983988039515867231873 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 66182951964118547601695619 + (64444457820892117515625 : Int) * 9) * (22060983988039515867231873 : Int) = (2472701929055799135530972 : Int) * 9 * 66182951964118547601695619 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G011082E2LogY ^ 2) * q11EdgeS005G011082E2LogH5)) = N3.frac (2472701929055799135530972) (22060983988039515867231873) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22060983988039515867231873 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (22060983988039515867231873 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2472701929055799135530972 : Int) * 22060983988039515867231873 = (2472701929055799135530972 : Int) * 22060983988039515867231873 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G011082E2LogY ^ 2) * q11EdgeS005G011082E2LogH5)) = q11EdgeS005G011082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G011082E2LogY ^ 2) 4 1 q11EdgeS005G011082E2LogH5 q11EdgeS005G011082E2LogH4 q11EdgeS005G011082E2LogH5_exact hBridge32
theorem q11EdgeS005G011082E2LogH3_exact : hsum (q11EdgeS005G011082E2LogY ^ 2) 3 3 = q11EdgeS005G011082E2LogH3 := by
  have hBridge1 : q11EdgeS005G011082E2LogY = N3.frac (253859129875) (2452882385427) := by simp only [q11EdgeS005G011082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2452882385427 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2452882385427 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6016631996738049781972329 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (253859129875 : Int) * (253859129875 : Int) * (6016631996738049781972329 : Int) = (64444457820892117515625 : Int) * 2452882385427 * 2452882385427 := by decide +kernel
  have hBridge6 : (q11EdgeS005G011082E2LogY * q11EdgeS005G011082E2LogY) = N3.frac (64444457820892117515625) (6016631996738049781972329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082E2LogY ^ 2) = (q11EdgeS005G011082E2LogY * q11EdgeS005G011082E2LogY) := pow_two q11EdgeS005G011082E2LogY
  have hBridge8 : (q11EdgeS005G011082E2LogY ^ 2) = N3.frac (64444457820892117515625) (6016631996738049781972329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082E2LogH3 = N3.frac (133848285688159062045230220998262221041380682904717) (929129754993750358311232065936500439572776589895519) := by simp only [q11EdgeS005G011082E2LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G011082E2LogH4 = N3.frac (2472701929055799135530972) (22060983988039515867231873) := by simp only [q11EdgeS005G011082E2LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6016631996738049781972329 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (22060983988039515867231873 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (132732822141964336901604580848071491367539512842217 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (64444457820892117515625 : Int) * (2472701929055799135530972 : Int) * (132732822141964336901604580848071491367539512842217 : Int) = (159351935170675020517948592884389953405881437500 : Int) * 6016631996738049781972329 * 22060983988039515867231873 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G011082E2LogY ^ 2) * q11EdgeS005G011082E2LogH4) = N3.frac (159351935170675020517948592884389953405881437500) (132732822141964336901604580848071491367539512842217) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (132732822141964336901604580848071491367539512842217 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (929129754993750358311232065936500439572776589895519 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 132732822141964336901604580848071491367539512842217 + (159351935170675020517948592884389953405881437500 : Int) * 7) * (929129754993750358311232065936500439572776589895519 : Int) = (133848285688159062045230220998262221041380682904717 : Int) * 7 * 132732822141964336901604580848071491367539512842217 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G011082E2LogY ^ 2) * q11EdgeS005G011082E2LogH4)) = N3.frac (133848285688159062045230220998262221041380682904717) (929129754993750358311232065936500439572776589895519) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (929129754993750358311232065936500439572776589895519 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (929129754993750358311232065936500439572776589895519 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (133848285688159062045230220998262221041380682904717 : Int) * 929129754993750358311232065936500439572776589895519 = (133848285688159062045230220998262221041380682904717 : Int) * 929129754993750358311232065936500439572776589895519 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G011082E2LogY ^ 2) * q11EdgeS005G011082E2LogH4)) = q11EdgeS005G011082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G011082E2LogY ^ 2) 3 2 q11EdgeS005G011082E2LogH4 q11EdgeS005G011082E2LogH3 q11EdgeS005G011082E2LogH4_exact hBridge32
theorem q11EdgeS005G011082E2LogH2_exact : hsum (q11EdgeS005G011082E2LogY ^ 2) 2 4 = q11EdgeS005G011082E2LogH2 := by
  have hBridge1 : q11EdgeS005G011082E2LogY = N3.frac (253859129875) (2452882385427) := by simp only [q11EdgeS005G011082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2452882385427 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2452882385427 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6016631996738049781972329 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (253859129875 : Int) * (253859129875 : Int) * (6016631996738049781972329 : Int) = (64444457820892117515625 : Int) * 2452882385427 * 2452882385427 := by decide +kernel
  have hBridge6 : (q11EdgeS005G011082E2LogY * q11EdgeS005G011082E2LogY) = N3.frac (64444457820892117515625) (6016631996738049781972329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082E2LogY ^ 2) = (q11EdgeS005G011082E2LogY * q11EdgeS005G011082E2LogY) := pow_two q11EdgeS005G011082E2LogY
  have hBridge8 : (q11EdgeS005G011082E2LogY ^ 2) = N3.frac (64444457820892117515625) (6016631996738049781972329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082E2LogH2 = N3.frac (5633360714023929622686581226034441942319340440568680748673045709901027609376) (27951159065083915994744821439791624486263229370491064720347984498539295468755) := by simp only [q11EdgeS005G011082E2LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G011082E2LogH3 = N3.frac (133848285688159062045230220998262221041380682904717) (929129754993750358311232065936500439572776589895519) := by simp only [q11EdgeS005G011082E2LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6016631996738049781972329 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (929129754993750358311232065936500439572776589895519 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (5590231813016783198948964287958324897252645874098212944069596899707859093751 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (64444457820892117515625 : Int) * (133848285688159062045230220998262221041380682904717 : Int) * (5590231813016783198948964287958324897252645874098212944069596899707859093751 : Int) = (8625780201429284747523387615223409013338913294093560920689762038633703125 : Int) * 6016631996738049781972329 * 929129754993750358311232065936500439572776589895519 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G011082E2LogY ^ 2) * q11EdgeS005G011082E2LogH3) = N3.frac (8625780201429284747523387615223409013338913294093560920689762038633703125) (5590231813016783198948964287958324897252645874098212944069596899707859093751) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (5590231813016783198948964287958324897252645874098212944069596899707859093751 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (27951159065083915994744821439791624486263229370491064720347984498539295468755 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 5590231813016783198948964287958324897252645874098212944069596899707859093751 + (8625780201429284747523387615223409013338913294093560920689762038633703125 : Int) * 5) * (27951159065083915994744821439791624486263229370491064720347984498539295468755 : Int) = (5633360714023929622686581226034441942319340440568680748673045709901027609376 : Int) * 5 * 5590231813016783198948964287958324897252645874098212944069596899707859093751 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G011082E2LogY ^ 2) * q11EdgeS005G011082E2LogH3)) = N3.frac (5633360714023929622686581226034441942319340440568680748673045709901027609376) (27951159065083915994744821439791624486263229370491064720347984498539295468755) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (27951159065083915994744821439791624486263229370491064720347984498539295468755 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (27951159065083915994744821439791624486263229370491064720347984498539295468755 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (5633360714023929622686581226034441942319340440568680748673045709901027609376 : Int) * 27951159065083915994744821439791624486263229370491064720347984498539295468755 = (5633360714023929622686581226034441942319340440568680748673045709901027609376 : Int) * 27951159065083915994744821439791624486263229370491064720347984498539295468755 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G011082E2LogY ^ 2) * q11EdgeS005G011082E2LogH3)) = q11EdgeS005G011082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G011082E2LogY ^ 2) 2 3 q11EdgeS005G011082E2LogH3 q11EdgeS005G011082E2LogH2 q11EdgeS005G011082E2LogH3_exact hBridge32
theorem q11EdgeS005G011082E2LogH1_exact : hsum (q11EdgeS005G011082E2LogY ^ 2) 1 5 = q11EdgeS005G011082E2LogH1 := by
  have hBridge1 : q11EdgeS005G011082E2LogY = N3.frac (253859129875) (2452882385427) := by simp only [q11EdgeS005G011082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2452882385427 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2452882385427 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6016631996738049781972329 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (253859129875 : Int) * (253859129875 : Int) * (6016631996738049781972329 : Int) = (64444457820892117515625 : Int) * 2452882385427 * 2452882385427 := by decide +kernel
  have hBridge6 : (q11EdgeS005G011082E2LogY * q11EdgeS005G011082E2LogY) = N3.frac (64444457820892117515625) (6016631996738049781972329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082E2LogY ^ 2) = (q11EdgeS005G011082E2LogY * q11EdgeS005G011082E2LogY) := pow_two q11EdgeS005G011082E2LogY
  have hBridge8 : (q11EdgeS005G011082E2LogY ^ 2) = N3.frac (64444457820892117515625) (6016631996738049781972329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082E2LogH1 = N3.frac (11284063640511535983815399815224918763663083706330772266499694535791761275341488443885108524448238693) (33634367595379736450563386403818973405328991786447088523780002703582680610403741709013826943298816079) := by simp only [q11EdgeS005G011082E2LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G011082E2LogH2 = N3.frac (5633360714023929622686581226034441942319340440568680748673045709901027609376) (27951159065083915994744821439791624486263229370491064720347984498539295468755) := by simp only [q11EdgeS005G011082E2LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6016631996738049781972329 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (27951159065083915994744821439791624486263229370491064720347984498539295468755 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (33634367595379736450563386403818973405328991786447088523780002703582680610403741709013826943298816079 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (64444457820892117515625 : Int) * (5633360714023929622686581226034441942319340440568680748673045709901027609376 : Int) * (33634367595379736450563386403818973405328991786447088523780002703582680610403741709013826943298816079 : Int) = (72607775384957166960937680618594295220086444181742758573026967930867738540241207547166210015300000 : Int) * 6016631996738049781972329 * 27951159065083915994744821439791624486263229370491064720347984498539295468755 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G011082E2LogY ^ 2) * q11EdgeS005G011082E2LogH2) = N3.frac (72607775384957166960937680618594295220086444181742758573026967930867738540241207547166210015300000) (33634367595379736450563386403818973405328991786447088523780002703582680610403741709013826943298816079) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (33634367595379736450563386403818973405328991786447088523780002703582680610403741709013826943298816079 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (33634367595379736450563386403818973405328991786447088523780002703582680610403741709013826943298816079 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 33634367595379736450563386403818973405328991786447088523780002703582680610403741709013826943298816079 + (72607775384957166960937680618594295220086444181742758573026967930867738540241207547166210015300000 : Int) * 3) * (33634367595379736450563386403818973405328991786447088523780002703582680610403741709013826943298816079 : Int) = (11284063640511535983815399815224918763663083706330772266499694535791761275341488443885108524448238693 : Int) * 3 * 33634367595379736450563386403818973405328991786447088523780002703582680610403741709013826943298816079 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G011082E2LogY ^ 2) * q11EdgeS005G011082E2LogH2)) = N3.frac (11284063640511535983815399815224918763663083706330772266499694535791761275341488443885108524448238693) (33634367595379736450563386403818973405328991786447088523780002703582680610403741709013826943298816079) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (33634367595379736450563386403818973405328991786447088523780002703582680610403741709013826943298816079 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (33634367595379736450563386403818973405328991786447088523780002703582680610403741709013826943298816079 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11284063640511535983815399815224918763663083706330772266499694535791761275341488443885108524448238693 : Int) * 33634367595379736450563386403818973405328991786447088523780002703582680610403741709013826943298816079 = (11284063640511535983815399815224918763663083706330772266499694535791761275341488443885108524448238693 : Int) * 33634367595379736450563386403818973405328991786447088523780002703582680610403741709013826943298816079 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G011082E2LogY ^ 2) * q11EdgeS005G011082E2LogH2)) = q11EdgeS005G011082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G011082E2LogY ^ 2) 1 4 q11EdgeS005G011082E2LogH2 q11EdgeS005G011082E2LogH1 q11EdgeS005G011082E2LogH2_exact hBridge32
theorem q11EdgeS005G011082E2LogH0_exact : hsum (q11EdgeS005G011082E2LogY ^ 2) 0 6 = q11EdgeS005G011082E2LogH0 := by
  have hBridge1 : q11EdgeS005G011082E2LogY = N3.frac (253859129875) (2452882385427) := by simp only [q11EdgeS005G011082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2452882385427 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2452882385427 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6016631996738049781972329 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (253859129875 : Int) * (253859129875 : Int) * (6016631996738049781972329 : Int) = (64444457820892117515625 : Int) * 2452882385427 * 2452882385427 := by decide +kernel
  have hBridge6 : (q11EdgeS005G011082E2LogY * q11EdgeS005G011082E2LogY) = N3.frac (64444457820892117515625) (6016631996738049781972329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082E2LogY ^ 2) = (q11EdgeS005G011082E2LogY * q11EdgeS005G011082E2LogY) := pow_two q11EdgeS005G011082E2LogY
  have hBridge8 : (q11EdgeS005G011082E2LogY ^ 2) = N3.frac (64444457820892117515625) (6016631996738049781972329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082E2LogH0 = N3.frac (203092807627740349803807856252797352663341893398027331463444460428323409414517400325074856982083990470952054348152729395356116) (202365612264411141769054324972152620407572306712845537186387376839129815416801054433245584938610015083487959646616023238277991) := by simp only [q11EdgeS005G011082E2LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G011082E2LogH1 = N3.frac (11284063640511535983815399815224918763663083706330772266499694535791761275341488443885108524448238693) (33634367595379736450563386403818973405328991786447088523780002703582680610403741709013826943298816079) := by simp only [q11EdgeS005G011082E2LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6016631996738049781972329 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (33634367595379736450563386403818973405328991786447088523780002703582680610403741709013826943298816079 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (202365612264411141769054324972152620407572306712845537186387376839129815416801054433245584938610015083487959646616023238277991 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (64444457820892117515625 : Int) * (11284063640511535983815399815224918763663083706330772266499694535791761275341488443885108524448238693 : Int) * (202365612264411141769054324972152620407572306712845537186387376839129815416801054433245584938610015083487959646616023238277991 : Int) = (727195363329208034753531280644732255769586685181794277057083589193593997716345891829272043473975387464094701536706157078125 : Int) * 6016631996738049781972329 * 33634367595379736450563386403818973405328991786447088523780002703582680610403741709013826943298816079 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G011082E2LogY ^ 2) * q11EdgeS005G011082E2LogH1) = N3.frac (727195363329208034753531280644732255769586685181794277057083589193593997716345891829272043473975387464094701536706157078125) (202365612264411141769054324972152620407572306712845537186387376839129815416801054433245584938610015083487959646616023238277991) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (202365612264411141769054324972152620407572306712845537186387376839129815416801054433245584938610015083487959646616023238277991 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (202365612264411141769054324972152620407572306712845537186387376839129815416801054433245584938610015083487959646616023238277991 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 202365612264411141769054324972152620407572306712845537186387376839129815416801054433245584938610015083487959646616023238277991 + (727195363329208034753531280644732255769586685181794277057083589193593997716345891829272043473975387464094701536706157078125 : Int) * 1) * (202365612264411141769054324972152620407572306712845537186387376839129815416801054433245584938610015083487959646616023238277991 : Int) = (203092807627740349803807856252797352663341893398027331463444460428323409414517400325074856982083990470952054348152729395356116 : Int) * 1 * 202365612264411141769054324972152620407572306712845537186387376839129815416801054433245584938610015083487959646616023238277991 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G011082E2LogY ^ 2) * q11EdgeS005G011082E2LogH1)) = N3.frac (203092807627740349803807856252797352663341893398027331463444460428323409414517400325074856982083990470952054348152729395356116) (202365612264411141769054324972152620407572306712845537186387376839129815416801054433245584938610015083487959646616023238277991) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (202365612264411141769054324972152620407572306712845537186387376839129815416801054433245584938610015083487959646616023238277991 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (202365612264411141769054324972152620407572306712845537186387376839129815416801054433245584938610015083487959646616023238277991 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (203092807627740349803807856252797352663341893398027331463444460428323409414517400325074856982083990470952054348152729395356116 : Int) * 202365612264411141769054324972152620407572306712845537186387376839129815416801054433245584938610015083487959646616023238277991 = (203092807627740349803807856252797352663341893398027331463444460428323409414517400325074856982083990470952054348152729395356116 : Int) * 202365612264411141769054324972152620407572306712845537186387376839129815416801054433245584938610015083487959646616023238277991 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G011082E2LogY ^ 2) * q11EdgeS005G011082E2LogH1)) = q11EdgeS005G011082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G011082E2LogY ^ 2) 0 5 q11EdgeS005G011082E2LogH1 q11EdgeS005G011082E2LogH0 q11EdgeS005G011082E2LogH1_exact hBridge32
theorem q11EdgeS005G011082E2LogP0_exact : (q11EdgeS005G011082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G011082E2LogP0 := by
  have hBridge1 : q11EdgeS005G011082E2LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G011082E2LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G011082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G011082E2LogP1_exact : (q11EdgeS005G011082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G011082E2LogP1 := by
  have hBridge1 : q11EdgeS005G011082E2LogP1 = N3.frac (64444457820892117515625) (6016631996738049781972329) := by simp only [q11EdgeS005G011082E2LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G011082E2LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G011082E2LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G011082E2LogY = N3.frac (253859129875) (2452882385427) := by simp only [q11EdgeS005G011082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2452882385427 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2452882385427 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6016631996738049781972329 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (253859129875 : Int) * (253859129875 : Int) * (6016631996738049781972329 : Int) = (64444457820892117515625 : Int) * 2452882385427 * 2452882385427 := by decide +kernel
  have hBridge8 : (q11EdgeS005G011082E2LogY * q11EdgeS005G011082E2LogY) = N3.frac (64444457820892117515625) (6016631996738049781972329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082E2LogY ^ 2) = (q11EdgeS005G011082E2LogY * q11EdgeS005G011082E2LogY) := pow_two q11EdgeS005G011082E2LogY
  have hBridge10 : (q11EdgeS005G011082E2LogY ^ 2) = N3.frac (64444457820892117515625) (6016631996738049781972329) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6016631996738049781972329 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (6016631996738049781972329 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (64444457820892117515625 : Int) * (6016631996738049781972329 : Int) = (64444457820892117515625 : Int) * 1 * 6016631996738049781972329 := by decide +kernel
  have hBridge15 : (q11EdgeS005G011082E2LogP0 * (q11EdgeS005G011082E2LogY ^ 2)) = N3.frac (64444457820892117515625) (6016631996738049781972329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6016631996738049781972329 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (6016631996738049781972329 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (64444457820892117515625 : Int) * 6016631996738049781972329 = (64444457820892117515625 : Int) * 6016631996738049781972329 := by decide +kernel
  have hBridge19 : (q11EdgeS005G011082E2LogP0 * (q11EdgeS005G011082E2LogY ^ 2)) = q11EdgeS005G011082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082E2LogY ^ 2) 0 q11EdgeS005G011082E2LogP0 q11EdgeS005G011082E2LogP1 q11EdgeS005G011082E2LogP0_exact hBridge19
theorem q11EdgeS005G011082E2LogP2_exact : (q11EdgeS005G011082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G011082E2LogP2 := by
  have hBridge1 : q11EdgeS005G011082E2LogP2 = N3.frac (4153088143828743211613152880536684922119140625) (36199860584172091882255794776746770372965321684241) := by simp only [q11EdgeS005G011082E2LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G011082E2LogP1 = N3.frac (64444457820892117515625) (6016631996738049781972329) := by simp only [q11EdgeS005G011082E2LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G011082E2LogY = N3.frac (253859129875) (2452882385427) := by simp only [q11EdgeS005G011082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2452882385427 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2452882385427 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6016631996738049781972329 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (253859129875 : Int) * (253859129875 : Int) * (6016631996738049781972329 : Int) = (64444457820892117515625 : Int) * 2452882385427 * 2452882385427 := by decide +kernel
  have hBridge8 : (q11EdgeS005G011082E2LogY * q11EdgeS005G011082E2LogY) = N3.frac (64444457820892117515625) (6016631996738049781972329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082E2LogY ^ 2) = (q11EdgeS005G011082E2LogY * q11EdgeS005G011082E2LogY) := pow_two q11EdgeS005G011082E2LogY
  have hBridge10 : (q11EdgeS005G011082E2LogY ^ 2) = N3.frac (64444457820892117515625) (6016631996738049781972329) := hBridge9.trans hBridge8
  have hInt11 : (6016631996738049781972329 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6016631996738049781972329 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (36199860584172091882255794776746770372965321684241 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (64444457820892117515625 : Int) * (64444457820892117515625 : Int) * (36199860584172091882255794776746770372965321684241 : Int) = (4153088143828743211613152880536684922119140625 : Int) * 6016631996738049781972329 * 6016631996738049781972329 := by decide +kernel
  have hBridge15 : (q11EdgeS005G011082E2LogP1 * (q11EdgeS005G011082E2LogY ^ 2)) = N3.frac (4153088143828743211613152880536684922119140625) (36199860584172091882255794776746770372965321684241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (36199860584172091882255794776746770372965321684241 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (36199860584172091882255794776746770372965321684241 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4153088143828743211613152880536684922119140625 : Int) * 36199860584172091882255794776746770372965321684241 = (4153088143828743211613152880536684922119140625 : Int) * 36199860584172091882255794776746770372965321684241 := by decide +kernel
  have hBridge19 : (q11EdgeS005G011082E2LogP1 * (q11EdgeS005G011082E2LogY ^ 2)) = q11EdgeS005G011082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082E2LogY ^ 2) 1 q11EdgeS005G011082E2LogP1 q11EdgeS005G011082E2LogP2 q11EdgeS005G011082E2LogP1_exact hBridge19
theorem q11EdgeS005G011082E2LogP3_exact : (q11EdgeS005G011082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G011082E2LogP3 := by
  have hBridge1 : q11EdgeS005G011082E2LogP3 = N3.frac (267643513711418577881459306036368300022494642791855261844635009765625) (217801239468186358400608998232142528464388800289540764054659619469137367289) := by simp only [q11EdgeS005G011082E2LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G011082E2LogP2 = N3.frac (4153088143828743211613152880536684922119140625) (36199860584172091882255794776746770372965321684241) := by simp only [q11EdgeS005G011082E2LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G011082E2LogY = N3.frac (253859129875) (2452882385427) := by simp only [q11EdgeS005G011082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2452882385427 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2452882385427 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6016631996738049781972329 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (253859129875 : Int) * (253859129875 : Int) * (6016631996738049781972329 : Int) = (64444457820892117515625 : Int) * 2452882385427 * 2452882385427 := by decide +kernel
  have hBridge8 : (q11EdgeS005G011082E2LogY * q11EdgeS005G011082E2LogY) = N3.frac (64444457820892117515625) (6016631996738049781972329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082E2LogY ^ 2) = (q11EdgeS005G011082E2LogY * q11EdgeS005G011082E2LogY) := pow_two q11EdgeS005G011082E2LogY
  have hBridge10 : (q11EdgeS005G011082E2LogY ^ 2) = N3.frac (64444457820892117515625) (6016631996738049781972329) := hBridge9.trans hBridge8
  have hInt11 : (36199860584172091882255794776746770372965321684241 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6016631996738049781972329 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (217801239468186358400608998232142528464388800289540764054659619469137367289 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4153088143828743211613152880536684922119140625 : Int) * (64444457820892117515625 : Int) * (217801239468186358400608998232142528464388800289540764054659619469137367289 : Int) = (267643513711418577881459306036368300022494642791855261844635009765625 : Int) * 36199860584172091882255794776746770372965321684241 * 6016631996738049781972329 := by decide +kernel
  have hBridge15 : (q11EdgeS005G011082E2LogP2 * (q11EdgeS005G011082E2LogY ^ 2)) = N3.frac (267643513711418577881459306036368300022494642791855261844635009765625) (217801239468186358400608998232142528464388800289540764054659619469137367289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (217801239468186358400608998232142528464388800289540764054659619469137367289 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (217801239468186358400608998232142528464388800289540764054659619469137367289 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (267643513711418577881459306036368300022494642791855261844635009765625 : Int) * 217801239468186358400608998232142528464388800289540764054659619469137367289 = (267643513711418577881459306036368300022494642791855261844635009765625 : Int) * 217801239468186358400608998232142528464388800289540764054659619469137367289 := by decide +kernel
  have hBridge19 : (q11EdgeS005G011082E2LogP2 * (q11EdgeS005G011082E2LogY ^ 2)) = q11EdgeS005G011082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082E2LogY ^ 2) 2 q11EdgeS005G011082E2LogP2 q11EdgeS005G011082E2LogP3 q11EdgeS005G011082E2LogP2_exact hBridge19
theorem q11EdgeS005G011082E2LogP4_exact : (q11EdgeS005G011082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G011082E2LogP4 := by
  have hBridge1 : q11EdgeS005G011082E2LogP4 = N3.frac (17248141130410875661171465572801286348635462512289256013833978010317528038084506988525390625) (1310429906313496225346625444304635327480350329342094358069350754685039504301444482169369880907746081) := by simp only [q11EdgeS005G011082E2LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G011082E2LogP3 = N3.frac (267643513711418577881459306036368300022494642791855261844635009765625) (217801239468186358400608998232142528464388800289540764054659619469137367289) := by simp only [q11EdgeS005G011082E2LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G011082E2LogY = N3.frac (253859129875) (2452882385427) := by simp only [q11EdgeS005G011082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2452882385427 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2452882385427 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6016631996738049781972329 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (253859129875 : Int) * (253859129875 : Int) * (6016631996738049781972329 : Int) = (64444457820892117515625 : Int) * 2452882385427 * 2452882385427 := by decide +kernel
  have hBridge8 : (q11EdgeS005G011082E2LogY * q11EdgeS005G011082E2LogY) = N3.frac (64444457820892117515625) (6016631996738049781972329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082E2LogY ^ 2) = (q11EdgeS005G011082E2LogY * q11EdgeS005G011082E2LogY) := pow_two q11EdgeS005G011082E2LogY
  have hBridge10 : (q11EdgeS005G011082E2LogY ^ 2) = N3.frac (64444457820892117515625) (6016631996738049781972329) := hBridge9.trans hBridge8
  have hInt11 : (217801239468186358400608998232142528464388800289540764054659619469137367289 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6016631996738049781972329 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1310429906313496225346625444304635327480350329342094358069350754685039504301444482169369880907746081 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (267643513711418577881459306036368300022494642791855261844635009765625 : Int) * (64444457820892117515625 : Int) * (1310429906313496225346625444304635327480350329342094358069350754685039504301444482169369880907746081 : Int) = (17248141130410875661171465572801286348635462512289256013833978010317528038084506988525390625 : Int) * 217801239468186358400608998232142528464388800289540764054659619469137367289 * 6016631996738049781972329 := by decide +kernel
  have hBridge15 : (q11EdgeS005G011082E2LogP3 * (q11EdgeS005G011082E2LogY ^ 2)) = N3.frac (17248141130410875661171465572801286348635462512289256013833978010317528038084506988525390625) (1310429906313496225346625444304635327480350329342094358069350754685039504301444482169369880907746081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1310429906313496225346625444304635327480350329342094358069350754685039504301444482169369880907746081 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1310429906313496225346625444304635327480350329342094358069350754685039504301444482169369880907746081 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (17248141130410875661171465572801286348635462512289256013833978010317528038084506988525390625 : Int) * 1310429906313496225346625444304635327480350329342094358069350754685039504301444482169369880907746081 = (17248141130410875661171465572801286348635462512289256013833978010317528038084506988525390625 : Int) * 1310429906313496225346625444304635327480350329342094358069350754685039504301444482169369880907746081 := by decide +kernel
  have hBridge19 : (q11EdgeS005G011082E2LogP3 * (q11EdgeS005G011082E2LogY ^ 2)) = q11EdgeS005G011082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082E2LogY ^ 2) 3 q11EdgeS005G011082E2LogP3 q11EdgeS005G011082E2LogP4 q11EdgeS005G011082E2LogP3_exact hBridge19
theorem q11EdgeS005G011082E2LogP5_exact : (q11EdgeS005G011082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G011082E2LogP5 := by
  have hBridge1 : q11EdgeS005G011082E2LogP5 = N3.frac (1111547103567558164630040654424299704480327579578565087247941444475156619550779717948246990890242159366607666015625) (7884374503808226302690428245668283911983336625175800150118988708018044756498742380516061750854935652603426999218806100192649) := by simp only [q11EdgeS005G011082E2LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G011082E2LogP4 = N3.frac (17248141130410875661171465572801286348635462512289256013833978010317528038084506988525390625) (1310429906313496225346625444304635327480350329342094358069350754685039504301444482169369880907746081) := by simp only [q11EdgeS005G011082E2LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G011082E2LogY = N3.frac (253859129875) (2452882385427) := by simp only [q11EdgeS005G011082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2452882385427 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2452882385427 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6016631996738049781972329 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (253859129875 : Int) * (253859129875 : Int) * (6016631996738049781972329 : Int) = (64444457820892117515625 : Int) * 2452882385427 * 2452882385427 := by decide +kernel
  have hBridge8 : (q11EdgeS005G011082E2LogY * q11EdgeS005G011082E2LogY) = N3.frac (64444457820892117515625) (6016631996738049781972329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082E2LogY ^ 2) = (q11EdgeS005G011082E2LogY * q11EdgeS005G011082E2LogY) := pow_two q11EdgeS005G011082E2LogY
  have hBridge10 : (q11EdgeS005G011082E2LogY ^ 2) = N3.frac (64444457820892117515625) (6016631996738049781972329) := hBridge9.trans hBridge8
  have hInt11 : (1310429906313496225346625444304635327480350329342094358069350754685039504301444482169369880907746081 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6016631996738049781972329 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (7884374503808226302690428245668283911983336625175800150118988708018044756498742380516061750854935652603426999218806100192649 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (17248141130410875661171465572801286348635462512289256013833978010317528038084506988525390625 : Int) * (64444457820892117515625 : Int) * (7884374503808226302690428245668283911983336625175800150118988708018044756498742380516061750854935652603426999218806100192649 : Int) = (1111547103567558164630040654424299704480327579578565087247941444475156619550779717948246990890242159366607666015625 : Int) * 1310429906313496225346625444304635327480350329342094358069350754685039504301444482169369880907746081 * 6016631996738049781972329 := by decide +kernel
  have hBridge15 : (q11EdgeS005G011082E2LogP4 * (q11EdgeS005G011082E2LogY ^ 2)) = N3.frac (1111547103567558164630040654424299704480327579578565087247941444475156619550779717948246990890242159366607666015625) (7884374503808226302690428245668283911983336625175800150118988708018044756498742380516061750854935652603426999218806100192649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7884374503808226302690428245668283911983336625175800150118988708018044756498742380516061750854935652603426999218806100192649 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (7884374503808226302690428245668283911983336625175800150118988708018044756498742380516061750854935652603426999218806100192649 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1111547103567558164630040654424299704480327579578565087247941444475156619550779717948246990890242159366607666015625 : Int) * 7884374503808226302690428245668283911983336625175800150118988708018044756498742380516061750854935652603426999218806100192649 = (1111547103567558164630040654424299704480327579578565087247941444475156619550779717948246990890242159366607666015625 : Int) * 7884374503808226302690428245668283911983336625175800150118988708018044756498742380516061750854935652603426999218806100192649 := by decide +kernel
  have hBridge19 : (q11EdgeS005G011082E2LogP4 * (q11EdgeS005G011082E2LogY ^ 2)) = q11EdgeS005G011082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082E2LogY ^ 2) 4 q11EdgeS005G011082E2LogP4 q11EdgeS005G011082E2LogP5 q11EdgeS005G011082E2LogP4_exact hBridge19
theorem q11EdgeS005G011082E2LogP6_exact : (q11EdgeS005G011082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G011082E2LogP6 := by
  have hBridge1 : q11EdgeS005G011082E2LogP6 = N3.frac (71633050431794304301432125423109415304288691138924942663254381270447097696374661486893715052875763416723950491301366128027439117431640625) (47437379913878259104299862531442404537431363503438900007822634772539717151369599388434716702862549924280683210070215892122238321449475168854087209521) := by simp only [q11EdgeS005G011082E2LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G011082E2LogP5 = N3.frac (1111547103567558164630040654424299704480327579578565087247941444475156619550779717948246990890242159366607666015625) (7884374503808226302690428245668283911983336625175800150118988708018044756498742380516061750854935652603426999218806100192649) := by simp only [q11EdgeS005G011082E2LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G011082E2LogY = N3.frac (253859129875) (2452882385427) := by simp only [q11EdgeS005G011082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2452882385427 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2452882385427 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6016631996738049781972329 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (253859129875 : Int) * (253859129875 : Int) * (6016631996738049781972329 : Int) = (64444457820892117515625 : Int) * 2452882385427 * 2452882385427 := by decide +kernel
  have hBridge8 : (q11EdgeS005G011082E2LogY * q11EdgeS005G011082E2LogY) = N3.frac (64444457820892117515625) (6016631996738049781972329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082E2LogY ^ 2) = (q11EdgeS005G011082E2LogY * q11EdgeS005G011082E2LogY) := pow_two q11EdgeS005G011082E2LogY
  have hBridge10 : (q11EdgeS005G011082E2LogY ^ 2) = N3.frac (64444457820892117515625) (6016631996738049781972329) := hBridge9.trans hBridge8
  have hInt11 : (7884374503808226302690428245668283911983336625175800150118988708018044756498742380516061750854935652603426999218806100192649 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6016631996738049781972329 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (47437379913878259104299862531442404537431363503438900007822634772539717151369599388434716702862549924280683210070215892122238321449475168854087209521 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1111547103567558164630040654424299704480327579578565087247941444475156619550779717948246990890242159366607666015625 : Int) * (64444457820892117515625 : Int) * (47437379913878259104299862531442404537431363503438900007822634772539717151369599388434716702862549924280683210070215892122238321449475168854087209521 : Int) = (71633050431794304301432125423109415304288691138924942663254381270447097696374661486893715052875763416723950491301366128027439117431640625 : Int) * 7884374503808226302690428245668283911983336625175800150118988708018044756498742380516061750854935652603426999218806100192649 * 6016631996738049781972329 := by decide +kernel
  have hBridge15 : (q11EdgeS005G011082E2LogP5 * (q11EdgeS005G011082E2LogY ^ 2)) = N3.frac (71633050431794304301432125423109415304288691138924942663254381270447097696374661486893715052875763416723950491301366128027439117431640625) (47437379913878259104299862531442404537431363503438900007822634772539717151369599388434716702862549924280683210070215892122238321449475168854087209521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (47437379913878259104299862531442404537431363503438900007822634772539717151369599388434716702862549924280683210070215892122238321449475168854087209521 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (47437379913878259104299862531442404537431363503438900007822634772539717151369599388434716702862549924280683210070215892122238321449475168854087209521 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (71633050431794304301432125423109415304288691138924942663254381270447097696374661486893715052875763416723950491301366128027439117431640625 : Int) * 47437379913878259104299862531442404537431363503438900007822634772539717151369599388434716702862549924280683210070215892122238321449475168854087209521 = (71633050431794304301432125423109415304288691138924942663254381270447097696374661486893715052875763416723950491301366128027439117431640625 : Int) * 47437379913878259104299862531442404537431363503438900007822634772539717151369599388434716702862549924280683210070215892122238321449475168854087209521 := by decide +kernel
  have hBridge19 : (q11EdgeS005G011082E2LogP5 * (q11EdgeS005G011082E2LogY ^ 2)) = q11EdgeS005G011082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082E2LogY ^ 2) 5 q11EdgeS005G011082E2LogP5 q11EdgeS005G011082E2LogP6 q11EdgeS005G011082E2LogP5_exact hBridge19
def q11EdgeS005G011082E2LogPositive : QI := ⟨((990527388817 : Rat) / 1099511627776), ((990527388819 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G011082E2LogPositive_exact : logPos q11EdgeS005G011082E2LogArgument q11EdgeS005G011082E2LogK = q11EdgeS005G011082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G011082E2LogArgument q11EdgeS005G011082E2LogK q11EdgeS005G011082E2LogDown q11EdgeS005G011082E2LogUp q11EdgeS005G011082E2LogY q11EdgeS005G011082E2LogH0 q11EdgeS005G011082E2LogP6 q11EdgeS005G011082E2LogPositive
    q11EdgeS005G011082E2LogDown_exact q11EdgeS005G011082E2LogUp_exact q11EdgeS005G011082E2LogY_exact q11EdgeS005G011082E2LogH0_exact q11EdgeS005G011082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G011082E2LogDown = N3.frac (1353370757651) (1099511627776) := by simp only [q11EdgeS005G011082E2LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G011082E2LogUp = N3.frac (338342689413) (274877906944) := by simp only [q11EdgeS005G011082E2LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G011082E2LogY = N3.frac (253859129875) (2452882385427) := by simp only [q11EdgeS005G011082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G011082E2LogH0 = N3.frac (203092807627740349803807856252797352663341893398027331463444460428323409414517400325074856982083990470952054348152729395356116) (202365612264411141769054324972152620407572306712845537186387376839129815416801054433245584938610015083487959646616023238277991) := by simp only [q11EdgeS005G011082E2LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G011082E2LogP6 = N3.frac (71633050431794304301432125423109415304288691138924942663254381270447097696374661486893715052875763416723950491301366128027439117431640625) (47437379913878259104299862531442404537431363503438900007822634772539717151369599388434716702862549924280683210070215892122238321449475168854087209521) := by simp only [q11EdgeS005G011082E2LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1353370757651 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G011082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2452882385427 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2452882385427 ≤ (253859129875 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G011082E2LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2452882385427 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (202365612264411141769054324972152620407572306712845537186387376839129815416801054433245584938610015083487959646616023238277991 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (496379045739524168479954649367644974892434800663789446356737102813645912874481170651708303917933677151658397017424627029027783779833237157 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (253859129875 : Int) * (203092807627740349803807856252797352663341893398027331463444460428323409414517400325074856982083990470952054348152729395356116 : Int) * (496379045739524168479954649367644974892434800663789446356737102813645912874481170651708303917933677151658397017424627029027783779833237157 : Int) = (51556963428248928113622789350024213981819486867658225406778221094723050519062770439570545337711910285123679979665762197911438473519565500 : Int) * 2452882385427 * 202365612264411141769054324972152620407572306712845537186387376839129815416801054433245584938610015083487959646616023238277991 := by decide +kernel
  have hBridge21 : (q11EdgeS005G011082E2LogY * q11EdgeS005G011082E2LogH0) = N3.frac (51556963428248928113622789350024213981819486867658225406778221094723050519062770439570545337711910285123679979665762197911438473519565500) (496379045739524168479954649367644974892434800663789446356737102813645912874481170651708303917933677151658397017424627029027783779833237157) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (496379045739524168479954649367644974892434800663789446356737102813645912874481170651708303917933677151658397017424627029027783779833237157 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (496379045739524168479954649367644974892434800663789446356737102813645912874481170651708303917933677151658397017424627029027783779833237157 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (51556963428248928113622789350024213981819486867658225406778221094723050519062770439570545337711910285123679979665762197911438473519565500 : Int) * (496379045739524168479954649367644974892434800663789446356737102813645912874481170651708303917933677151658397017424627029027783779833237157 : Int) = (103113926856497856227245578700048427963638973735316450813556442189446101038125540879141090675423820570247359959331524395822876947039131000 : Int) * 1 * 496379045739524168479954649367644974892434800663789446356737102813645912874481170651708303917933677151658397017424627029027783779833237157 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G011082E2LogY * q11EdgeS005G011082E2LogH0)) = N3.frac (103113926856497856227245578700048427963638973735316450813556442189446101038125540879141090675423820570247359959331524395822876947039131000) (496379045739524168479954649367644974892434800663789446356737102813645912874481170651708303917933677151658397017424627029027783779833237157) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2452882385427 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (47437379913878259104299862531442404537431363503438900007822634772539717151369599388434716702862549924280683210070215892122238321449475168854087209521 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (116358313601560560014629027198832624032835371421600356968932913341191418961351328188033108261778451817573480459414338905633680831391581072436017048588560426050467 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (253859129875 : Int) * (71633050431794304301432125423109415304288691138924942663254381270447097696374661486893715052875763416723950491301366128027439117431640625 : Int) * (116358313601560560014629027198832624032835371421600356968932913341191418961351328188033108261778451817573480459414338905633680831391581072436017048588560426050467 : Int) = (18184703852907295124942529076282422386066735488330108687428022365097197273420788507060512219929230917445899094794343561659843544475734233856201171875 : Int) * 2452882385427 * 47437379913878259104299862531442404537431363503438900007822634772539717151369599388434716702862549924280683210070215892122238321449475168854087209521 := by decide +kernel
  have hBridge31 : (q11EdgeS005G011082E2LogY * q11EdgeS005G011082E2LogP6) = N3.frac (18184703852907295124942529076282422386066735488330108687428022365097197273420788507060512219929230917445899094794343561659843544475734233856201171875) (116358313601560560014629027198832624032835371421600356968932913341191418961351328188033108261778451817573480459414338905633680831391581072436017048588560426050467) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2452882385427 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2452882385427 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (6016631996738049781972329 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (253859129875 : Int) * (253859129875 : Int) * (6016631996738049781972329 : Int) = (64444457820892117515625 : Int) * 2452882385427 * 2452882385427 := by decide +kernel
  have hBridge36 : (q11EdgeS005G011082E2LogY * q11EdgeS005G011082E2LogY) = N3.frac (64444457820892117515625) (6016631996738049781972329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G011082E2LogY ^ 2) = (q11EdgeS005G011082E2LogY * q11EdgeS005G011082E2LogY) := pow_two q11EdgeS005G011082E2LogY
  have hBridge38 : (q11EdgeS005G011082E2LogY ^ 2) = N3.frac (64444457820892117515625) (6016631996738049781972329) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (6016631996738049781972329 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (6016631996738049781972329 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 6016631996738049781972329 - (64444457820892117515625 : Int) * 1) * (6016631996738049781972329 : Int) = (5952187538917157664456704 : Int) * 1 * 6016631996738049781972329 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G011082E2LogY ^ 2)) = N3.frac (5952187538917157664456704) (6016631996738049781972329) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (116358313601560560014629027198832624032835371421600356968932913341191418961351328188033108261778451817573480459414338905633680831391581072436017048588560426050467 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (6016631996738049781972329 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (115111993660924114127996411739401192838097825773779483926865119750143956343261785327815306117082127352391233832573470327824696375722423733092259605059366752878592 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (5952187538917157664456704 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (18184703852907295124942529076282422386066735488330108687428022365097197273420788507060512219929230917445899094794343561659843544475734233856201171875 : Int) * 6016631996738049781972329 * (115111993660924114127996411739401192838097825773779483926865119750143956343261785327815306117082127352391233832573470327824696375722423733092259605059366752878592 : Int) = (18184703852907295124942529076282422386066735488330108687428022365097197273420788507060512219929230917445899094794343561659843544475734233856201171875 : Int) * 116358313601560560014629027198832624032835371421600356968932913341191418961351328188033108261778451817573480459414338905633680831391581072436017048588560426050467 * (5952187538917157664456704 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G011082E2LogY * q11EdgeS005G011082E2LogP6) / ((1 : Rat) - (q11EdgeS005G011082E2LogY ^ 2))) = N3.frac (18184703852907295124942529076282422386066735488330108687428022365097197273420788507060512219929230917445899094794343561659843544475734233856201171875) (115111993660924114127996411739401192838097825773779483926865119750143956343261785327815306117082127352391233832573470327824696375722423733092259605059366752878592) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (115111993660924114127996411739401192838097825773779483926865119750143956343261785327815306117082127352391233832573470327824696375722423733092259605059366752878592 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (57555996830462057063998205869700596419048912886889741963432559875071978171630892663907653058541063676195616916286735163912348187861211866546129802529683376439296 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (18184703852907295124942529076282422386066735488330108687428022365097197273420788507060512219929230917445899094794343561659843544475734233856201171875 : Int) * (57555996830462057063998205869700596419048912886889741963432559875071978171630892663907653058541063676195616916286735163912348187861211866546129802529683376439296 : Int) = (18184703852907295124942529076282422386066735488330108687428022365097197273420788507060512219929230917445899094794343561659843544475734233856201171875 : Int) * 1 * 115111993660924114127996411739401192838097825773779483926865119750143956343261785327815306117082127352391233832573470327824696375722423733092259605059366752878592 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G011082E2LogY * q11EdgeS005G011082E2LogP6) / ((1 : Rat) - (q11EdgeS005G011082E2LogY ^ 2)))) = N3.frac (18184703852907295124942529076282422386066735488330108687428022365097197273420788507060512219929230917445899094794343561659843544475734233856201171875) (57555996830462057063998205869700596419048912886889741963432559875071978171630892663907653058541063676195616916286735163912348187861211866546129802529683376439296) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS005G011082E2LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G011082E2LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS005G011082E2LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G011082E2LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((338342689413 : Int) * 1099511627776 - (1353370757651 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G011082E2LogUp - q11EdgeS005G011082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1353370757651 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1353370757651 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1353370757651 : Int) = (1 : Int) * 1099511627776 * (1353370757651 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G011082E2LogUp - q11EdgeS005G011082E2LogDown) / q11EdgeS005G011082E2LogDown) = N3.frac (1) (1353370757651) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (496379045739524168479954649367644974892434800663789446356737102813645912874481170651708303917933677151658397017424627029027783779833237157 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (57555996830462057063998205869700596419048912886889741963432559875071978171630892663907653058541063676195616916286735163912348187861211866546129802529683376439296 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (402891977813234399447987441087904174933342390208228193744027919125503847201416248647353571409787445733369318414007146147386437315028483065822908617707783635075072 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((103113926856497856227245578700048427963638973735316450813556442189446101038125540879141090675423820570247359959331524395822876947039131000 : Int) * 57555996830462057063998205869700596419048912886889741963432559875071978171630892663907653058541063676195616916286735163912348187861211866546129802529683376439296 - (18184703852907295124942529076282422386066735488330108687428022365097197273420788507060512219929230917445899094794343561659843544475734233856201171875 : Int) * 496379045739524168479954649367644974892434800663789446356737102813645912874481170651708303917933677151658397017424627029027783779833237157) * (402891977813234399447987441087904174933342390208228193744027919125503847201416248647353571409787445733369318414007146147386437315028483065822908617707783635075072 : Int) = (83693649616790222866873986592327888382866271350264378899852586627740477678643995094912029780716663287895795704576778265183047815810053899651201264604444312372875 : Int) * 496379045739524168479954649367644974892434800663789446356737102813645912874481170651708303917933677151658397017424627029027783779833237157 * 57555996830462057063998205869700596419048912886889741963432559875071978171630892663907653058541063676195616916286735163912348187861211866546129802529683376439296 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G011082E2LogY * q11EdgeS005G011082E2LogH0)) - ((2 : Rat) * ((q11EdgeS005G011082E2LogY * q11EdgeS005G011082E2LogP6) / ((1 : Rat) - (q11EdgeS005G011082E2LogY ^ 2))))) = N3.frac (83693649616790222866873986592327888382866271350264378899852586627740477678643995094912029780716663287895795704576778265183047815810053899651201264604444312372875) (402891977813234399447987441087904174933342390208228193744027919125503847201416248647353571409787445733369318414007146147386437315028483065822908617707783635075072) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G011082E2LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (402891977813234399447987441087904174933342390208228193744027919125503847201416248647353571409787445733369318414007146147386437315028483065822908617707783635075072 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (192113865763299178813928337615921103922530360321153733131422004282714770889957546542813096718686793200192126471522877763455599458231202633773283299306766336000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((83693649616790222866873986592327888382866271350264378899852586627740477678643995094912029780716663287895795704576778265183047815810053899651201264604444312372875 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 402891977813234399447987441087904174933342390208228193744027919125503847201416248647353571409787445733369318414007146147386437315028483065822908617707783635075072) * (192113865763299178813928337615921103922530360321153733131422004282714770889957546542813096718686793200192126471522877763455599458231202633773283299306766336000000000000000000000 : Int) = (173071426443220942831754051634920263789194011414839679825385984237763534696614009679901544158836965064352611000605336951426243003519180624311925605214426968929582079853229620487 : Int) * 402891977813234399447987441087904174933342390208228193744027919125503847201416248647353571409787445733369318414007146147386437315028483065822908617707783635075072 * 1000000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G011082E2LogY * q11EdgeS005G011082E2LogH0)) - ((2 : Rat) * ((q11EdgeS005G011082E2LogY * q11EdgeS005G011082E2LogP6) / ((1 : Rat) - (q11EdgeS005G011082E2LogY ^ 2))))) + ((q11EdgeS005G011082E2LogK : Rat) * L2.lo)) = N3.frac (173071426443220942831754051634920263789194011414839679825385984237763534696614009679901544158836965064352611000605336951426243003519180624311925605214426968929582079853229620487) (192113865763299178813928337615921103922530360321153733131422004282714770889957546542813096718686793200192126471522877763455599458231202633773283299306766336000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (496379045739524168479954649367644974892434800663789446356737102813645912874481170651708303917933677151658397017424627029027783779833237157 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (57555996830462057063998205869700596419048912886889741963432559875071978171630892663907653058541063676195616916286735163912348187861211866546129802529683376439296 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (402891977813234399447987441087904174933342390208228193744027919125503847201416248647353571409787445733369318414007146147386437315028483065822908617707783635075072 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((103113926856497856227245578700048427963638973735316450813556442189446101038125540879141090675423820570247359959331524395822876947039131000 : Int) * 57555996830462057063998205869700596419048912886889741963432559875071978171630892663907653058541063676195616916286735163912348187861211866546129802529683376439296 + (18184703852907295124942529076282422386066735488330108687428022365097197273420788507060512219929230917445899094794343561659843544475734233856201171875 : Int) * 496379045739524168479954649367644974892434800663789446356737102813645912874481170651708303917933677151658397017424627029027783779833237157) * (402891977813234399447987441087904174933342390208228193744027919125503847201416248647353571409787445733369318414007146147386437315028483065822908617707783635075072 : Int) = (83693649617044808720814688724077083789934225263669313196689208149364469991755355856739920819815510458974804937421020852510168625673291709273861543878431128779125 : Int) * 496379045739524168479954649367644974892434800663789446356737102813645912874481170651708303917933677151658397017424627029027783779833237157 * 57555996830462057063998205869700596419048912886889741963432559875071978171630892663907653058541063676195616916286735163912348187861211866546129802529683376439296 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G011082E2LogY * q11EdgeS005G011082E2LogH0)) + ((2 : Rat) * ((q11EdgeS005G011082E2LogY * q11EdgeS005G011082E2LogP6) / ((1 : Rat) - (q11EdgeS005G011082E2LogY ^ 2))))) = N3.frac (83693649617044808720814688724077083789934225263669313196689208149364469991755355856739920819815510458974804937421020852510168625673291709273861543878431128779125) (402891977813234399447987441087904174933342390208228193744027919125503847201416248647353571409787445733369318414007146147386437315028483065822908617707783635075072) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (402891977813234399447987441087904174933342390208228193744027919125503847201416248647353571409787445733369318414007146147386437315028483065822908617707783635075072 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1353370757651 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (402891977813234399447987441087904174933342390208228193744027919125503847201416248647353571409787445733369318414007146147386437315028483065822908617707783635075072 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((83693649617044808720814688724077083789934225263669313196689208149364469991755355856739920819815510458974804937421020852510168625673291709273861543878431128779125 : Int) * 1353370757651 + (1 : Int) * 402891977813234399447987441087904174933342390208228193744027919125503847201416248647353571409787445733369318414007146147386437315028483065822908617707783635075072) * (402891977813234399447987441087904174933342390208228193744027919125503847201416248647353571409787445733369318414007146147386437315028483065822908617707783635075072 : Int) = (83693649617342503920401031511087131685290340893893848272063277178163138634318297358876235510968995096790774051430164043413365397546060450371949296199333228673397 : Int) * 402891977813234399447987441087904174933342390208228193744027919125503847201416248647353571409787445733369318414007146147386437315028483065822908617707783635075072 * 1353370757651 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G011082E2LogY * q11EdgeS005G011082E2LogH0)) + ((2 : Rat) * ((q11EdgeS005G011082E2LogY * q11EdgeS005G011082E2LogP6) / ((1 : Rat) - (q11EdgeS005G011082E2LogY ^ 2))))) + ((q11EdgeS005G011082E2LogUp - q11EdgeS005G011082E2LogDown) / q11EdgeS005G011082E2LogDown)) = N3.frac (83693649617342503920401031511087131685290340893893848272063277178163138634318297358876235510968995096790774051430164043413365397546060450371949296199333228673397) (402891977813234399447987441087904174933342390208228193744027919125503847201416248647353571409787445733369318414007146147386437315028483065822908617707783635075072) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G011082E2LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (402891977813234399447987441087904174933342390208228193744027919125503847201416248647353571409787445733369318414007146147386437315028483065822908617707783635075072 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (192113865763299178813928337615921103922530360321153733131422004282714770889957546542813096718686793200192126471522877763455599458231202633773283299306766336000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((83693649617342503920401031511087131685290340893893848272063277178163138634318297358876235510968995096790774051430164043413365397546060450371949296199333228673397 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 402891977813234399447987441087904174933342390208228193744027919125503847201416248647353571409787445733369318414007146147386437315028483065822908617707783635075072) * (192113865763299178813928337615921103922530360321153733131422004282714770889957546542813096718686793200192126471522877763455599458231202633773283299306766336000000000000000000000 : Int) = (173071426443484290960039429564880742429689338880239123235851240423595982296701332955987259251235488422479409591390922938499992021306166830780571878307611153655507958672555918073 : Int) * 402891977813234399447987441087904174933342390208228193744027919125503847201416248647353571409787445733369318414007146147386437315028483065822908617707783635075072 * 500000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G011082E2LogY * q11EdgeS005G011082E2LogH0)) + ((2 : Rat) * ((q11EdgeS005G011082E2LogY * q11EdgeS005G011082E2LogP6) / ((1 : Rat) - (q11EdgeS005G011082E2LogY ^ 2))))) + ((q11EdgeS005G011082E2LogUp - q11EdgeS005G011082E2LogDown) / q11EdgeS005G011082E2LogDown)) + ((q11EdgeS005G011082E2LogK : Rat) * L2.hi)) = N3.frac (173071426443484290960039429564880742429689338880239123235851240423595982296701332955987259251235488422479409591390922938499992021306166830780571878307611153655507958672555918073) (192113865763299178813928337615921103922530360321153733131422004282714770889957546542813096718686793200192126471522877763455599458231202633773283299306766336000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (192113865763299178813928337615921103922530360321153733131422004282714770889957546542813096718686793200192126471522877763455599458231202633773283299306766336000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (990527388817 : Int) * 192113865763299178813928337615921103922530360321153733131422004282714770889957546542813096718686793200192126471522877763455599458231202633773283299306766336000000000000000000000 ≤ (173071426443220942831754051634920263789194011414839679825385984237763534696614009679901544158836965064352611000605336951426243003519180624311925605214426968929582079853229620487 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (173071426443220942831754051634920263789194011414839679825385984237763534696614009679901544158836965064352611000605336951426243003519180624311925605214426968929582079853229620487 : Int) * 1099511627776 < ((990527388817 : Int)+1) * 192113865763299178813928337615921103922530360321153733131422004282714770889957546542813096718686793200192126471522877763455599458231202633773283299306766336000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G011082E2LogY * q11EdgeS005G011082E2LogH0)) - ((2 : Rat) * ((q11EdgeS005G011082E2LogY * q11EdgeS005G011082E2LogP6) / ((1 : Rat) - (q11EdgeS005G011082E2LogY ^ 2))))) + ((q11EdgeS005G011082E2LogK : Rat) * L2.lo))) = N3.frac (990527388817) 1099511627776 := root129_rdn_cert (990527388817 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (192113865763299178813928337615921103922530360321153733131422004282714770889957546542813096718686793200192126471522877763455599458231202633773283299306766336000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((990527388819 : Int)-1) * 192113865763299178813928337615921103922530360321153733131422004282714770889957546542813096718686793200192126471522877763455599458231202633773283299306766336000000000000000000000 < (173071426443484290960039429564880742429689338880239123235851240423595982296701332955987259251235488422479409591390922938499992021306166830780571878307611153655507958672555918073 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (173071426443484290960039429564880742429689338880239123235851240423595982296701332955987259251235488422479409591390922938499992021306166830780571878307611153655507958672555918073 : Int) * 1099511627776 ≤ (990527388819 : Int) * 192113865763299178813928337615921103922530360321153733131422004282714770889957546542813096718686793200192126471522877763455599458231202633773283299306766336000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G011082E2LogY * q11EdgeS005G011082E2LogH0)) + ((2 : Rat) * ((q11EdgeS005G011082E2LogY * q11EdgeS005G011082E2LogP6) / ((1 : Rat) - (q11EdgeS005G011082E2LogY ^ 2))))) + ((q11EdgeS005G011082E2LogUp - q11EdgeS005G011082E2LogDown) / q11EdgeS005G011082E2LogDown)) + ((q11EdgeS005G011082E2LogK : Rat) * L2.hi))) = N3.frac (990527388819) 1099511627776 := root129_rup_cert (990527388819 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G011082E2LogPositive.lo = N3.frac (990527388817) (1099511627776) := by simp only [q11EdgeS005G011082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G011082E2LogPositive.hi = N3.frac (990527388819) (1099511627776) := by simp only [q11EdgeS005G011082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (990527388817 : Int) * 1099511627776 = (990527388817 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G011082E2LogY * q11EdgeS005G011082E2LogH0)) - ((2 : Rat) * ((q11EdgeS005G011082E2LogY * q11EdgeS005G011082E2LogP6) / ((1 : Rat) - (q11EdgeS005G011082E2LogY ^ 2))))) + ((q11EdgeS005G011082E2LogK : Rat) * L2.lo))) = q11EdgeS005G011082E2LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (990527388819 : Int) * 1099511627776 = (990527388819 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G011082E2LogY * q11EdgeS005G011082E2LogH0)) + ((2 : Rat) * ((q11EdgeS005G011082E2LogY * q11EdgeS005G011082E2LogP6) / ((1 : Rat) - (q11EdgeS005G011082E2LogY ^ 2))))) + ((q11EdgeS005G011082E2LogUp - q11EdgeS005G011082E2LogDown) / q11EdgeS005G011082E2LogDown)) + ((q11EdgeS005G011082E2LogK : Rat) * L2.hi))) = q11EdgeS005G011082E2LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G011082E2LogValue : QI := ⟨((990527388817 : Rat) / 1099511627776), ((990527388819 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G011082E2LogValue_exact : logI q11EdgeS005G011082E2LogArgument = q11EdgeS005G011082E2LogValue := by
  refine q11LogI082_exact q11EdgeS005G011082E2LogArgument q11EdgeS005G011082E2LogK q11EdgeS005G011082E2LogPositive q11EdgeS005G011082E2LogValue q11EdgeS005G011082E2LogK_exact q11EdgeS005G011082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G011082E2LogArgument = N3.frac (1399129780163654307990792910226922531782801) (568343690507555038615793327924970025000000) := by simp only [q11EdgeS005G011082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (568343690507555038615793327924970025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 568343690507555038615793327924970025000000 < (1399129780163654307990792910226922531782801 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G011082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G011082E2LogPositive.lo = N3.frac (990527388817) (1099511627776) := by simp only [q11EdgeS005G011082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G011082E2LogPositive.hi = N3.frac (990527388819) (1099511627776) := by simp only [q11EdgeS005G011082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G011082E2LogValue.lo = N3.frac (990527388817) (1099511627776) := by simp only [q11EdgeS005G011082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G011082E2LogValue.hi = N3.frac (990527388819) (1099511627776) := by simp only [q11EdgeS005G011082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (990527388817 : Int) * 1099511627776 = (990527388817 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G011082E2LogPositive.lo = q11EdgeS005G011082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (990527388819 : Int) * 1099511627776 = (990527388819 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G011082E2LogPositive.hi = q11EdgeS005G011082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G011082E2AtanMagnitude : Rat := ((822067591811483880151 : Rat) / 850490831612500000000)
def q11EdgeS005G011082E2AtanReduced : Rat := ((822067591811483880151 : Rat) / 850490831612500000000)
def q11EdgeS005G011082E2AtanRatio : Rat := ((736797872408435520604 : Rat) / 5868166101884451640453)
def q11EdgeS005G011082E2AtanDown : Rat := ((138052981795 : Rat) / 1099511627776)
def q11EdgeS005G011082E2AtanUp : Rat := ((34513245449 : Rat) / 274877906944)
def q11EdgeS005G011082E2AtanIndex : Nat := 3
theorem q11EdgeS005G011082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G011082E2AtanArgument = q11EdgeS005G011082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS005G011082E2AtanArgument = N3.frac (-822067591811483880151) (850490831612500000000) := by simp only [q11EdgeS005G011082E2AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (850490831612500000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-822067591811483880151 : Int) * 1 < (0 : Int) * 850490831612500000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G011082E2AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G011082E2AtanArgument) = N3.frac (822067591811483880151) (850490831612500000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-822067591811483880151) (850490831612500000000))
  have hBridge8 : q11EdgeS005G011082E2AtanMagnitude = N3.frac (822067591811483880151) (850490831612500000000) := by simp only [q11EdgeS005G011082E2AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (850490831612500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (850490831612500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (822067591811483880151 : Int) * 850490831612500000000 = (822067591811483880151 : Int) * 850490831612500000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G011082E2AtanArgument) = q11EdgeS005G011082E2AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G011082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS005G011082E2AtanMagnitude = q11EdgeS005G011082E2AtanReduced := by
  have hBridge1 : q11EdgeS005G011082E2AtanMagnitude = N3.frac (822067591811483880151) (850490831612500000000) := by simp only [q11EdgeS005G011082E2AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (850490831612500000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (822067591811483880151 : Int) * 1 ≤ (1 : Int) * 850490831612500000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G011082E2AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G011082E2AtanReduced = N3.frac (822067591811483880151) (850490831612500000000) := by simp only [q11EdgeS005G011082E2AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (850490831612500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (850490831612500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (822067591811483880151 : Int) * 850490831612500000000 = (822067591811483880151 : Int) * 850490831612500000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G011082E2AtanMagnitude = q11EdgeS005G011082E2AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G011082E2AtanIndex_exact : atIdx q11EdgeS005G011082E2AtanReduced = q11EdgeS005G011082E2AtanIndex := by
  have hBridge1 : q11EdgeS005G011082E2AtanReduced = N3.frac (822067591811483880151) (850490831612500000000) := by simp only [q11EdgeS005G011082E2AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt12 : (1 : Int) * 850490831612500000000 ≤ (822067591811483880151 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G011082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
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
  have hInt24 : (3 : Int) * 850490831612500000000 ≤ (822067591811483880151 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G011082E2AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (850490831612500000000 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 850490831612500000000 ≤ (822067591811483880151 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G011082E2AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G011082E2AtanIndex]
theorem q11EdgeS005G011082E2AtanRatio_exact : (q11EdgeS005G011082E2AtanReduced - (q11EdgeS005G011082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS005G011082E2AtanReduced * ((q11EdgeS005G011082E2AtanIndex : Rat) / 4)) = q11EdgeS005G011082E2AtanRatio := by
  have hBridge1 : q11EdgeS005G011082E2AtanReduced = N3.frac (822067591811483880151) (850490831612500000000) := by simp only [q11EdgeS005G011082E2AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G011082E2AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G011082E2AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G011082E2AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G011082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (850490831612500000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (850490831612500000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((822067591811483880151 : Int) * 4 - (3 : Int) * 850490831612500000000) * (850490831612500000000 : Int) = (184199468102108880151 : Int) * 850490831612500000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G011082E2AtanReduced - ((q11EdgeS005G011082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (184199468102108880151) (850490831612500000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (850490831612500000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3401963326450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (822067591811483880151 : Int) * (3 : Int) * (3401963326450000000000 : Int) = (2466202775434451640453 : Int) * 850490831612500000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G011082E2AtanReduced * ((q11EdgeS005G011082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (2466202775434451640453) (3401963326450000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (3401963326450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3401963326450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 3401963326450000000000 + (2466202775434451640453 : Int) * 1) * (3401963326450000000000 : Int) = (5868166101884451640453 : Int) * 1 * 3401963326450000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G011082E2AtanReduced * ((q11EdgeS005G011082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (5868166101884451640453) (3401963326450000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (850490831612500000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (3401963326450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (5868166101884451640453 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (5868166101884451640453 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (184199468102108880151 : Int) * 3401963326450000000000 * (5868166101884451640453 : Int) = (736797872408435520604 : Int) * 850490831612500000000 * (5868166101884451640453 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G011082E2AtanReduced - ((q11EdgeS005G011082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G011082E2AtanReduced * ((q11EdgeS005G011082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (736797872408435520604) (5868166101884451640453) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G011082E2AtanRatio = N3.frac (736797872408435520604) (5868166101884451640453) := by simp only [q11EdgeS005G011082E2AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (5868166101884451640453 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (5868166101884451640453 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (736797872408435520604 : Int) * 5868166101884451640453 = (736797872408435520604 : Int) * 5868166101884451640453 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G011082E2AtanReduced - ((q11EdgeS005G011082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G011082E2AtanReduced * ((q11EdgeS005G011082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G011082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G011082E2AtanDown_exact : rdn q11EdgeS005G011082E2AtanRatio = q11EdgeS005G011082E2AtanDown := by
  have hBridge1 : q11EdgeS005G011082E2AtanRatio = N3.frac (736797872408435520604) (5868166101884451640453) := by simp only [q11EdgeS005G011082E2AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (5868166101884451640453 : Nat) := by decide +kernel
  have hInt3 : (138052981795 : Int) * 5868166101884451640453 ≤ (736797872408435520604 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (736797872408435520604 : Int) * 1099511627776 < ((138052981795 : Int)+1) * 5868166101884451640453 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G011082E2AtanRatio) = N3.frac (138052981795) 1099511627776 := root129_rdn_cert (138052981795 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G011082E2AtanDown = N3.frac (138052981795) (1099511627776) := by simp only [q11EdgeS005G011082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (138052981795 : Int) * 1099511627776 = (138052981795 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G011082E2AtanRatio) = q11EdgeS005G011082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G011082E2AtanUp_exact : rup q11EdgeS005G011082E2AtanRatio = q11EdgeS005G011082E2AtanUp := by
  have hBridge1 : q11EdgeS005G011082E2AtanRatio = N3.frac (736797872408435520604) (5868166101884451640453) := by simp only [q11EdgeS005G011082E2AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (5868166101884451640453 : Nat) := by decide +kernel
  have hInt3 : ((138052981796 : Int)-1) * 5868166101884451640453 < (736797872408435520604 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (736797872408435520604 : Int) * 1099511627776 ≤ (138052981796 : Int) * 5868166101884451640453 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G011082E2AtanRatio) = N3.frac (138052981796) 1099511627776 := root129_rup_cert (138052981796 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G011082E2AtanUp = N3.frac (34513245449) (274877906944) := by simp only [q11EdgeS005G011082E2AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (138052981796 : Int) * 274877906944 = (34513245449 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G011082E2AtanRatio) = q11EdgeS005G011082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G011082E2AtanH0 : Rat := ((1780183352056497847519301360765248847744401876245131523454149180999854614280107227893457390184662089348202912907144360522793 : Rat) / (693 * 2 ^ 400))
def q11EdgeS005G011082E2AtanH1 : Rat := ((488797752998978540914965421523854939903921106831021691426012065638288710698961553498349982379455391 : Rat) / (693 * 2 ^ 320))
def q11EdgeS005G011082E2AtanH2 : Rat := ((1210804060960097736669138733507723657603179252354168407922770005588065464893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G011082E2AtanH3 : Rat := ((142937429873210962449280483374640137575672548761199 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G011082E2AtanH4 : Rat := ((13126656383718505508969711 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G011082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G011082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G011082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G011082E2AtanP1 : Rat := ((19058625782490601422025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G011082E2AtanP2 : Rat := ((363231216717015489345223745052392952155100625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G011082E2AtanP3 : Rat := ((6922687831928342554773466317100849264202793274885693904981966265625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G011082E2AtanP4 : Rat := ((131936916797723472685512541375880017307739201809505764269085588664207913225646203875390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G011082E2AtanP5 : Rat := ((2514536324143409894429239343932922349214862966265706076021990966793167700155814147238707913266903456527353515625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G011082E2AtanP6 : Rat := ((47923606818328735975721272369168199111222964547207297496422234043582443315119677551514723978862948893249499100259672246825508056640625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G011082E2AtanH6_exact : hsum (-q11EdgeS005G011082E2AtanDown ^ 2) 6 0 = q11EdgeS005G011082E2AtanH6 := by
  have hBridge1 : q11EdgeS005G011082E2AtanDown = N3.frac (138052981795) (1099511627776) := by simp only [q11EdgeS005G011082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (138052981795 : Int) * (138052981795 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19058625782490601422025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G011082E2AtanDown * q11EdgeS005G011082E2AtanDown) = N3.frac (19058625782490601422025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082E2AtanDown ^ 2) = (q11EdgeS005G011082E2AtanDown * q11EdgeS005G011082E2AtanDown) := pow_two q11EdgeS005G011082E2AtanDown
  have hBridge8 : (q11EdgeS005G011082E2AtanDown ^ 2) = N3.frac (19058625782490601422025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G011082E2AtanDown ^ 2)) = N3.frac (-19058625782490601422025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (19058625782490601422025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G011082E2AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G011082E2AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G011082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G011082E2AtanH5_exact : hsum (-q11EdgeS005G011082E2AtanDown ^ 2) 5 1 = q11EdgeS005G011082E2AtanH5 := by
  have hBridge1 : q11EdgeS005G011082E2AtanDown = N3.frac (138052981795) (1099511627776) := by simp only [q11EdgeS005G011082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (138052981795 : Int) * (138052981795 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19058625782490601422025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G011082E2AtanDown * q11EdgeS005G011082E2AtanDown) = N3.frac (19058625782490601422025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082E2AtanDown ^ 2) = (q11EdgeS005G011082E2AtanDown * q11EdgeS005G011082E2AtanDown) := pow_two q11EdgeS005G011082E2AtanDown
  have hBridge8 : (q11EdgeS005G011082E2AtanDown ^ 2) = N3.frac (19058625782490601422025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G011082E2AtanDown ^ 2)) = N3.frac (-19058625782490601422025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (19058625782490601422025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G011082E2AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G011082E2AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G011082E2AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G011082E2AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-19058625782490601422025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G011082E2AtanDown ^ 2)) * q11EdgeS005G011082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G011082E2AtanDown ^ 2)) * q11EdgeS005G011082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G011082E2AtanDown ^ 2)) * q11EdgeS005G011082E2AtanH6)) = q11EdgeS005G011082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G011082E2AtanDown ^ 2) 5 0 q11EdgeS005G011082E2AtanH6 q11EdgeS005G011082E2AtanH5 q11EdgeS005G011082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_94fd9fa0a95b5b7e : q11EdgeS005G011082E2AtanH4 = N3.frac (13126656383718505508969711) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G011082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082E2AtanH4_exact : hsum (-q11EdgeS005G011082E2AtanDown ^ 2) 4 2 = q11EdgeS005G011082E2AtanH4 := by
  have hBridge1 : q11EdgeS005G011082E2AtanDown = N3.frac (138052981795) (1099511627776) := by simp only [q11EdgeS005G011082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (138052981795 : Int) * (138052981795 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19058625782490601422025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G011082E2AtanDown * q11EdgeS005G011082E2AtanDown) = N3.frac (19058625782490601422025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082E2AtanDown ^ 2) = (q11EdgeS005G011082E2AtanDown * q11EdgeS005G011082E2AtanDown) := pow_two q11EdgeS005G011082E2AtanDown
  have hBridge8 : (q11EdgeS005G011082E2AtanDown ^ 2) = N3.frac (19058625782490601422025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G011082E2AtanDown ^ 2)) = N3.frac (-19058625782490601422025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (19058625782490601422025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G011082E2AtanH4 = N3.frac (13126656383718505508969711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_94fd9fa0a95b5b7e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G011082E2AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G011082E2AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-19058625782490601422025 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-19058625782490601422025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G011082E2AtanDown ^ 2)) * q11EdgeS005G011082E2AtanH5) = N3.frac (-19058625782490601422025) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-19058625782490601422025 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13126656383718505508969711 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G011082E2AtanDown ^ 2)) * q11EdgeS005G011082E2AtanH5)) = N3.frac (13126656383718505508969711) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13126656383718505508969711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13126656383718505508969711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G011082E2AtanDown ^ 2)) * q11EdgeS005G011082E2AtanH5)) = q11EdgeS005G011082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G011082E2AtanDown ^ 2) 4 1 q11EdgeS005G011082E2AtanH5 q11EdgeS005G011082E2AtanH4 q11EdgeS005G011082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a248982197d156ad : q11EdgeS005G011082E2AtanH3 = N3.frac (142937429873210962449280483374640137575672548761199) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G011082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082E2AtanH3_exact : hsum (-q11EdgeS005G011082E2AtanDown ^ 2) 3 3 = q11EdgeS005G011082E2AtanH3 := by
  have hBridge1 : q11EdgeS005G011082E2AtanDown = N3.frac (138052981795) (1099511627776) := by simp only [q11EdgeS005G011082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (138052981795 : Int) * (138052981795 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19058625782490601422025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G011082E2AtanDown * q11EdgeS005G011082E2AtanDown) = N3.frac (19058625782490601422025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082E2AtanDown ^ 2) = (q11EdgeS005G011082E2AtanDown * q11EdgeS005G011082E2AtanDown) := pow_two q11EdgeS005G011082E2AtanDown
  have hBridge8 : (q11EdgeS005G011082E2AtanDown ^ 2) = N3.frac (19058625782490601422025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G011082E2AtanDown ^ 2)) = N3.frac (-19058625782490601422025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (19058625782490601422025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G011082E2AtanH3 = N3.frac (142937429873210962449280483374640137575672548761199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a248982197d156ad
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G011082E2AtanH4 = N3.frac (13126656383718505508969711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_94fd9fa0a95b5b7e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-19058625782490601422025 : Int) * (13126656383718505508969711 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-250176031792632350412045009181697338609253284775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G011082E2AtanDown ^ 2)) * q11EdgeS005G011082E2AtanH4) = N3.frac (-250176031792632350412045009181697338609253284775) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-250176031792632350412045009181697338609253284775 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (142937429873210962449280483374640137575672548761199 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G011082E2AtanDown ^ 2)) * q11EdgeS005G011082E2AtanH4)) = N3.frac (142937429873210962449280483374640137575672548761199) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (142937429873210962449280483374640137575672548761199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (142937429873210962449280483374640137575672548761199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G011082E2AtanDown ^ 2)) * q11EdgeS005G011082E2AtanH4)) = q11EdgeS005G011082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G011082E2AtanDown ^ 2) 3 2 q11EdgeS005G011082E2AtanH4 q11EdgeS005G011082E2AtanH3 q11EdgeS005G011082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_9a7fa20f2ee3a93d : q11EdgeS005G011082E2AtanH2 = N3.frac (1210804060960097736669138733507723657603179252354168407922770005588065464893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G011082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082E2AtanH2_exact : hsum (-q11EdgeS005G011082E2AtanDown ^ 2) 2 4 = q11EdgeS005G011082E2AtanH2 := by
  have hBridge1 : q11EdgeS005G011082E2AtanDown = N3.frac (138052981795) (1099511627776) := by simp only [q11EdgeS005G011082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (138052981795 : Int) * (138052981795 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19058625782490601422025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G011082E2AtanDown * q11EdgeS005G011082E2AtanDown) = N3.frac (19058625782490601422025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082E2AtanDown ^ 2) = (q11EdgeS005G011082E2AtanDown * q11EdgeS005G011082E2AtanDown) := pow_two q11EdgeS005G011082E2AtanDown
  have hBridge8 : (q11EdgeS005G011082E2AtanDown ^ 2) = N3.frac (19058625782490601422025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G011082E2AtanDown ^ 2)) = N3.frac (-19058625782490601422025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (19058625782490601422025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G011082E2AtanH2 = N3.frac (1210804060960097736669138733507723657603179252354168407922770005588065464893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9a7fa20f2ee3a93d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G011082E2AtanH3 = N3.frac (142937429873210962449280483374640137575672548761199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a248982197d156ad
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-19058625782490601422025 : Int) * (142937429873210962449280483374640137575672548761199 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-2724190986264520746417286901423774773053417636127106011100618381544007975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G011082E2AtanDown ^ 2)) * q11EdgeS005G011082E2AtanH3) = N3.frac (-2724190986264520746417286901423774773053417636127106011100618381544007975) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-2724190986264520746417286901423774773053417636127106011100618381544007975 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1210804060960097736669138733507723657603179252354168407922770005588065464893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G011082E2AtanDown ^ 2)) * q11EdgeS005G011082E2AtanH3)) = N3.frac (1210804060960097736669138733507723657603179252354168407922770005588065464893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1210804060960097736669138733507723657603179252354168407922770005588065464893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1210804060960097736669138733507723657603179252354168407922770005588065464893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G011082E2AtanDown ^ 2)) * q11EdgeS005G011082E2AtanH3)) = q11EdgeS005G011082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G011082E2AtanDown ^ 2) 2 3 q11EdgeS005G011082E2AtanH3 q11EdgeS005G011082E2AtanH2 q11EdgeS005G011082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e12abcee0c2d7229 : q11EdgeS005G011082E2AtanH1 = N3.frac (488797752998978540914965421523854939903921106831021691426012065638288710698961553498349982379455391) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G011082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082E2AtanH1_exact : hsum (-q11EdgeS005G011082E2AtanDown ^ 2) 1 5 = q11EdgeS005G011082E2AtanH1 := by
  have hBridge1 : q11EdgeS005G011082E2AtanDown = N3.frac (138052981795) (1099511627776) := by simp only [q11EdgeS005G011082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (138052981795 : Int) * (138052981795 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19058625782490601422025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G011082E2AtanDown * q11EdgeS005G011082E2AtanDown) = N3.frac (19058625782490601422025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082E2AtanDown ^ 2) = (q11EdgeS005G011082E2AtanDown * q11EdgeS005G011082E2AtanDown) := pow_two q11EdgeS005G011082E2AtanDown
  have hBridge8 : (q11EdgeS005G011082E2AtanDown ^ 2) = N3.frac (19058625782490601422025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G011082E2AtanDown ^ 2)) = N3.frac (-19058625782490601422025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (19058625782490601422025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G011082E2AtanH1 = N3.frac (488797752998978540914965421523854939903921106831021691426012065638288710698961553498349982379455391) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e12abcee0c2d7229
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G011082E2AtanH2 = N3.frac (1210804060960097736669138733507723657603179252354168407922770005588065464893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9a7fa20f2ee3a93d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-19058625782490601422025 : Int) * (1210804060960097736669138733507723657603179252354168407922770005588065464893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-4615252298751688118284592601311598569303637833365098431754545768644045956366413556954259702893665 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G011082E2AtanDown ^ 2)) * q11EdgeS005G011082E2AtanH2) = N3.frac (-4615252298751688118284592601311598569303637833365098431754545768644045956366413556954259702893665) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-4615252298751688118284592601311598569303637833365098431754545768644045956366413556954259702893665 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (488797752998978540914965421523854939903921106831021691426012065638288710698961553498349982379455391 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G011082E2AtanDown ^ 2)) * q11EdgeS005G011082E2AtanH2)) = N3.frac (488797752998978540914965421523854939903921106831021691426012065638288710698961553498349982379455391) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (488797752998978540914965421523854939903921106831021691426012065638288710698961553498349982379455391 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (488797752998978540914965421523854939903921106831021691426012065638288710698961553498349982379455391 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G011082E2AtanDown ^ 2)) * q11EdgeS005G011082E2AtanH2)) = q11EdgeS005G011082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G011082E2AtanDown ^ 2) 1 4 q11EdgeS005G011082E2AtanH2 q11EdgeS005G011082E2AtanH1 q11EdgeS005G011082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_06d4143daa92b6a1 : q11EdgeS005G011082E2AtanH0 = N3.frac (1780183352056497847519301360765248847744401876245131523454149180999854614280107227893457390184662089348202912907144360522793) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G011082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082E2AtanH0_exact : hsum (-q11EdgeS005G011082E2AtanDown ^ 2) 0 6 = q11EdgeS005G011082E2AtanH0 := by
  have hBridge1 : q11EdgeS005G011082E2AtanDown = N3.frac (138052981795) (1099511627776) := by simp only [q11EdgeS005G011082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (138052981795 : Int) * (138052981795 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19058625782490601422025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G011082E2AtanDown * q11EdgeS005G011082E2AtanDown) = N3.frac (19058625782490601422025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082E2AtanDown ^ 2) = (q11EdgeS005G011082E2AtanDown * q11EdgeS005G011082E2AtanDown) := pow_two q11EdgeS005G011082E2AtanDown
  have hBridge8 : (q11EdgeS005G011082E2AtanDown ^ 2) = N3.frac (19058625782490601422025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G011082E2AtanDown ^ 2)) = N3.frac (-19058625782490601422025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (19058625782490601422025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G011082E2AtanH0 = N3.frac (1780183352056497847519301360765248847744401876245131523454149180999854614280107227893457390184662089348202912907144360522793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_06d4143daa92b6a1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G011082E2AtanH1 = N3.frac (488797752998978540914965421523854939903921106831021691426012065638288710698961553498349982379455391) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e12abcee0c2d7229
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-19058625782490601422025 : Int) * (488797752998978540914965421523854939903921106831021691426012065638288710698961553498349982379455391 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-9315813457729805112250625432838381166084238185520370937497753082814187777563719984886839638473427836877985269969652386775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G011082E2AtanDown ^ 2)) * q11EdgeS005G011082E2AtanH1) = N3.frac (-9315813457729805112250625432838381166084238185520370937497753082814187777563719984886839638473427836877985269969652386775) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-9315813457729805112250625432838381166084238185520370937497753082814187777563719984886839638473427836877985269969652386775 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1780183352056497847519301360765248847744401876245131523454149180999854614280107227893457390184662089348202912907144360522793 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G011082E2AtanDown ^ 2)) * q11EdgeS005G011082E2AtanH1)) = N3.frac (1780183352056497847519301360765248847744401876245131523454149180999854614280107227893457390184662089348202912907144360522793) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1780183352056497847519301360765248847744401876245131523454149180999854614280107227893457390184662089348202912907144360522793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1780183352056497847519301360765248847744401876245131523454149180999854614280107227893457390184662089348202912907144360522793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G011082E2AtanDown ^ 2)) * q11EdgeS005G011082E2AtanH1)) = q11EdgeS005G011082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G011082E2AtanDown ^ 2) 0 5 q11EdgeS005G011082E2AtanH1 q11EdgeS005G011082E2AtanH0 q11EdgeS005G011082E2AtanH1_exact hBridge33
theorem q11EdgeS005G011082E2AtanP0_exact : (q11EdgeS005G011082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G011082E2AtanP0 := by
  have hBridge1 : q11EdgeS005G011082E2AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G011082E2AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G011082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a9b31f0c648a9041 : q11EdgeS005G011082E2AtanP1 = N3.frac (19058625782490601422025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G011082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082E2AtanP1_exact : (q11EdgeS005G011082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G011082E2AtanP1 := by
  have hBridge1 : q11EdgeS005G011082E2AtanP1 = N3.frac (19058625782490601422025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a9b31f0c648a9041
  have hBridge2 : q11EdgeS005G011082E2AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G011082E2AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G011082E2AtanDown = N3.frac (138052981795) (1099511627776) := by simp only [q11EdgeS005G011082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (138052981795 : Int) * (138052981795 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19058625782490601422025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G011082E2AtanDown * q11EdgeS005G011082E2AtanDown) = N3.frac (19058625782490601422025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082E2AtanDown ^ 2) = (q11EdgeS005G011082E2AtanDown * q11EdgeS005G011082E2AtanDown) := pow_two q11EdgeS005G011082E2AtanDown
  have hBridge10 : (q11EdgeS005G011082E2AtanDown ^ 2) = N3.frac (19058625782490601422025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (19058625782490601422025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19058625782490601422025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G011082E2AtanP0 * (q11EdgeS005G011082E2AtanDown ^ 2)) = N3.frac (19058625782490601422025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19058625782490601422025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (19058625782490601422025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G011082E2AtanP0 * (q11EdgeS005G011082E2AtanDown ^ 2)) = q11EdgeS005G011082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082E2AtanDown ^ 2) 0 q11EdgeS005G011082E2AtanP0 q11EdgeS005G011082E2AtanP1 q11EdgeS005G011082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_7b4f7b2a78bf54d9 : q11EdgeS005G011082E2AtanP2 = N3.frac (363231216717015489345223745052392952155100625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G011082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082E2AtanP2_exact : (q11EdgeS005G011082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G011082E2AtanP2 := by
  have hBridge1 : q11EdgeS005G011082E2AtanP2 = N3.frac (363231216717015489345223745052392952155100625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7b4f7b2a78bf54d9
  have hBridge2 : q11EdgeS005G011082E2AtanP1 = N3.frac (19058625782490601422025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a9b31f0c648a9041
  have hBridge3 : q11EdgeS005G011082E2AtanDown = N3.frac (138052981795) (1099511627776) := by simp only [q11EdgeS005G011082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (138052981795 : Int) * (138052981795 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19058625782490601422025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G011082E2AtanDown * q11EdgeS005G011082E2AtanDown) = N3.frac (19058625782490601422025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082E2AtanDown ^ 2) = (q11EdgeS005G011082E2AtanDown * q11EdgeS005G011082E2AtanDown) := pow_two q11EdgeS005G011082E2AtanDown
  have hBridge10 : (q11EdgeS005G011082E2AtanDown ^ 2) = N3.frac (19058625782490601422025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (19058625782490601422025 : Int) * (19058625782490601422025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (363231216717015489345223745052392952155100625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G011082E2AtanP1 * (q11EdgeS005G011082E2AtanDown ^ 2)) = N3.frac (363231216717015489345223745052392952155100625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (363231216717015489345223745052392952155100625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (363231216717015489345223745052392952155100625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G011082E2AtanP1 * (q11EdgeS005G011082E2AtanDown ^ 2)) = q11EdgeS005G011082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082E2AtanDown ^ 2) 1 q11EdgeS005G011082E2AtanP1 q11EdgeS005G011082E2AtanP2 q11EdgeS005G011082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_96d5abb940596954 : q11EdgeS005G011082E2AtanP3 = N3.frac (6922687831928342554773466317100849264202793274885693904981966265625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G011082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082E2AtanP3_exact : (q11EdgeS005G011082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G011082E2AtanP3 := by
  have hBridge1 : q11EdgeS005G011082E2AtanP3 = N3.frac (6922687831928342554773466317100849264202793274885693904981966265625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_96d5abb940596954
  have hBridge2 : q11EdgeS005G011082E2AtanP2 = N3.frac (363231216717015489345223745052392952155100625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7b4f7b2a78bf54d9
  have hBridge3 : q11EdgeS005G011082E2AtanDown = N3.frac (138052981795) (1099511627776) := by simp only [q11EdgeS005G011082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (138052981795 : Int) * (138052981795 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19058625782490601422025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G011082E2AtanDown * q11EdgeS005G011082E2AtanDown) = N3.frac (19058625782490601422025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082E2AtanDown ^ 2) = (q11EdgeS005G011082E2AtanDown * q11EdgeS005G011082E2AtanDown) := pow_two q11EdgeS005G011082E2AtanDown
  have hBridge10 : (q11EdgeS005G011082E2AtanDown ^ 2) = N3.frac (19058625782490601422025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (363231216717015489345223745052392952155100625 : Int) * (19058625782490601422025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (6922687831928342554773466317100849264202793274885693904981966265625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G011082E2AtanP2 * (q11EdgeS005G011082E2AtanDown ^ 2)) = N3.frac (6922687831928342554773466317100849264202793274885693904981966265625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6922687831928342554773466317100849264202793274885693904981966265625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (6922687831928342554773466317100849264202793274885693904981966265625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G011082E2AtanP2 * (q11EdgeS005G011082E2AtanDown ^ 2)) = q11EdgeS005G011082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082E2AtanDown ^ 2) 2 q11EdgeS005G011082E2AtanP2 q11EdgeS005G011082E2AtanP3 q11EdgeS005G011082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_37c0b94d5a14ea9e : q11EdgeS005G011082E2AtanP4 = N3.frac (131936916797723472685512541375880017307739201809505764269085588664207913225646203875390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G011082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082E2AtanP4_exact : (q11EdgeS005G011082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G011082E2AtanP4 := by
  have hBridge1 : q11EdgeS005G011082E2AtanP4 = N3.frac (131936916797723472685512541375880017307739201809505764269085588664207913225646203875390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_37c0b94d5a14ea9e
  have hBridge2 : q11EdgeS005G011082E2AtanP3 = N3.frac (6922687831928342554773466317100849264202793274885693904981966265625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_96d5abb940596954
  have hBridge3 : q11EdgeS005G011082E2AtanDown = N3.frac (138052981795) (1099511627776) := by simp only [q11EdgeS005G011082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (138052981795 : Int) * (138052981795 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19058625782490601422025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G011082E2AtanDown * q11EdgeS005G011082E2AtanDown) = N3.frac (19058625782490601422025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082E2AtanDown ^ 2) = (q11EdgeS005G011082E2AtanDown * q11EdgeS005G011082E2AtanDown) := pow_two q11EdgeS005G011082E2AtanDown
  have hBridge10 : (q11EdgeS005G011082E2AtanDown ^ 2) = N3.frac (19058625782490601422025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6922687831928342554773466317100849264202793274885693904981966265625 : Int) * (19058625782490601422025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (131936916797723472685512541375880017307739201809505764269085588664207913225646203875390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G011082E2AtanP3 * (q11EdgeS005G011082E2AtanDown ^ 2)) = N3.frac (131936916797723472685512541375880017307739201809505764269085588664207913225646203875390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (131936916797723472685512541375880017307739201809505764269085588664207913225646203875390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (131936916797723472685512541375880017307739201809505764269085588664207913225646203875390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G011082E2AtanP3 * (q11EdgeS005G011082E2AtanDown ^ 2)) = q11EdgeS005G011082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082E2AtanDown ^ 2) 3 q11EdgeS005G011082E2AtanP3 q11EdgeS005G011082E2AtanP4 q11EdgeS005G011082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_8a3fc077166b50bd : q11EdgeS005G011082E2AtanP5 = N3.frac (2514536324143409894429239343932922349214862966265706076021990966793167700155814147238707913266903456527353515625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G011082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082E2AtanP5_exact : (q11EdgeS005G011082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G011082E2AtanP5 := by
  have hBridge1 : q11EdgeS005G011082E2AtanP5 = N3.frac (2514536324143409894429239343932922349214862966265706076021990966793167700155814147238707913266903456527353515625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8a3fc077166b50bd
  have hBridge2 : q11EdgeS005G011082E2AtanP4 = N3.frac (131936916797723472685512541375880017307739201809505764269085588664207913225646203875390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_37c0b94d5a14ea9e
  have hBridge3 : q11EdgeS005G011082E2AtanDown = N3.frac (138052981795) (1099511627776) := by simp only [q11EdgeS005G011082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (138052981795 : Int) * (138052981795 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19058625782490601422025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G011082E2AtanDown * q11EdgeS005G011082E2AtanDown) = N3.frac (19058625782490601422025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082E2AtanDown ^ 2) = (q11EdgeS005G011082E2AtanDown * q11EdgeS005G011082E2AtanDown) := pow_two q11EdgeS005G011082E2AtanDown
  have hBridge10 : (q11EdgeS005G011082E2AtanDown ^ 2) = N3.frac (19058625782490601422025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (131936916797723472685512541375880017307739201809505764269085588664207913225646203875390625 : Int) * (19058625782490601422025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (2514536324143409894429239343932922349214862966265706076021990966793167700155814147238707913266903456527353515625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G011082E2AtanP4 * (q11EdgeS005G011082E2AtanDown ^ 2)) = N3.frac (2514536324143409894429239343932922349214862966265706076021990966793167700155814147238707913266903456527353515625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2514536324143409894429239343932922349214862966265706076021990966793167700155814147238707913266903456527353515625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (2514536324143409894429239343932922349214862966265706076021990966793167700155814147238707913266903456527353515625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G011082E2AtanP4 * (q11EdgeS005G011082E2AtanDown ^ 2)) = q11EdgeS005G011082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082E2AtanDown ^ 2) 4 q11EdgeS005G011082E2AtanP4 q11EdgeS005G011082E2AtanP5 q11EdgeS005G011082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_1a61f694ecfa9856 : q11EdgeS005G011082E2AtanP6 = N3.frac (47923606818328735975721272369168199111222964547207297496422234043582443315119677551514723978862948893249499100259672246825508056640625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G011082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082E2AtanP6_exact : (q11EdgeS005G011082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G011082E2AtanP6 := by
  have hBridge1 : q11EdgeS005G011082E2AtanP6 = N3.frac (47923606818328735975721272369168199111222964547207297496422234043582443315119677551514723978862948893249499100259672246825508056640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_1a61f694ecfa9856
  have hBridge2 : q11EdgeS005G011082E2AtanP5 = N3.frac (2514536324143409894429239343932922349214862966265706076021990966793167700155814147238707913266903456527353515625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8a3fc077166b50bd
  have hBridge3 : q11EdgeS005G011082E2AtanDown = N3.frac (138052981795) (1099511627776) := by simp only [q11EdgeS005G011082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (138052981795 : Int) * (138052981795 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19058625782490601422025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G011082E2AtanDown * q11EdgeS005G011082E2AtanDown) = N3.frac (19058625782490601422025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082E2AtanDown ^ 2) = (q11EdgeS005G011082E2AtanDown * q11EdgeS005G011082E2AtanDown) := pow_two q11EdgeS005G011082E2AtanDown
  have hBridge10 : (q11EdgeS005G011082E2AtanDown ^ 2) = N3.frac (19058625782490601422025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2514536324143409894429239343932922349214862966265706076021990966793167700155814147238707913266903456527353515625 : Int) * (19058625782490601422025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (47923606818328735975721272369168199111222964547207297496422234043582443315119677551514723978862948893249499100259672246825508056640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G011082E2AtanP5 * (q11EdgeS005G011082E2AtanDown ^ 2)) = N3.frac (47923606818328735975721272369168199111222964547207297496422234043582443315119677551514723978862948893249499100259672246825508056640625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (47923606818328735975721272369168199111222964547207297496422234043582443315119677551514723978862948893249499100259672246825508056640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (47923606818328735975721272369168199111222964547207297496422234043582443315119677551514723978862948893249499100259672246825508056640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G011082E2AtanP5 * (q11EdgeS005G011082E2AtanDown ^ 2)) = q11EdgeS005G011082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082E2AtanDown ^ 2) 5 q11EdgeS005G011082E2AtanP5 q11EdgeS005G011082E2AtanP6 q11EdgeS005G011082E2AtanP5_exact hBridge19
def q11EdgeS005G011082E2AtanSeries : QI := ⟨((3862366948794059391206473238941043739738770151920411818833191963202513989023304112775837377458379306308883467389076283803611744077617396285988814266670612329905 : Rat) / (9009 * 2 ^ 520)), ((3862366948831352995488293097109495061163632556449816653859743341991283646739685042739884123032509171848064452031881831483870386476957131792738579597322617244239 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS005G011082E2AtanShifted : QI := ⟨((11330136202612367466546803790700714139000069392498792885540123880604505471729760371299813798775862243231718714119349821281588893114696347775019151631810908388578482641016107109 : Rat) / (4295825958251953125 * 2 ^ 520)), ((11330136202630150442846443654300734382113586379669425710806838715818293111792568546680495802199431258365560731552595036565532962802540939407756302456165427534728947514538545051 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G011082E2AtanPositive : QI := ⟨((11330136202612367466546803790700714139000069392498792885540123880604505471729760371299813798775862243231718714119349821281588893114696347775019151631810908388578482641016107109 : Rat) / (4295825958251953125 * 2 ^ 520)), ((11330136202630150442846443654300734382113586379669425710806838715818293111792568546680495802199431258365560731552595036565532962802540939407756302456165427534728947514538545051 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G011082E2AtanValue : QI := ⟨((-844871254203 : Rat) / 1099511627776), ((-844871254201 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_e7aec9e6830e4be5 : q11EdgeS005G011082E2AtanSeries.lo = N3.frac (3862366948794059391206473238941043739738770151920411818833191963202513989023304112775837377458379306308883467389076283803611744077617396285988814266670612329905) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G011082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_25067efc83768b05 : q11EdgeS005G011082E2AtanSeries.hi = N3.frac (3862366948831352995488293097109495061163632556449816653859743341991283646739685042739884123032509171848064452031881831483870386476957131792738579597322617244239) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G011082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082E2AtanSeries_exact : atser q11EdgeS005G011082E2AtanRatio = q11EdgeS005G011082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G011082E2AtanRatio q11EdgeS005G011082E2AtanDown q11EdgeS005G011082E2AtanUp q11EdgeS005G011082E2AtanH0 q11EdgeS005G011082E2AtanP6 q11EdgeS005G011082E2AtanSeries
    q11EdgeS005G011082E2AtanDown_exact q11EdgeS005G011082E2AtanUp_exact q11EdgeS005G011082E2AtanH0_exact q11EdgeS005G011082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G011082E2AtanDown = N3.frac (138052981795) (1099511627776) := by simp only [q11EdgeS005G011082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G011082E2AtanUp = N3.frac (34513245449) (274877906944) := by simp only [q11EdgeS005G011082E2AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G011082E2AtanH0 = N3.frac (1780183352056497847519301360765248847744401876245131523454149180999854614280107227893457390184662089348202912907144360522793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_06d4143daa92b6a1
  have hBridge7 : q11EdgeS005G011082E2AtanP6 = N3.frac (47923606818328735975721272369168199111222964547207297496422234043582443315119677551514723978862948893249499100259672246825508056640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_1a61f694ecfa9856
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (138052981795 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G011082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (138052981795 : Int) * (1780183352056497847519301360765248847744401876245131523454149180999854614280107227893457390184662089348202912907144360522793 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (245759619893217773155038796668843626446302639034432985164796272401787088962858390163023389286771367109014120151535970928690058711553435 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G011082E2AtanDown * q11EdgeS005G011082E2AtanH0) = N3.frac (245759619893217773155038796668843626446302639034432985164796272401787088962858390163023389286771367109014120151535970928690058711553435) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (138052981795 : Int) * (47923606818328735975721272369168199111222964547207297496422234043582443315119677551514723978862948893249499100259672246825508056640625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (6615996819641474859981610376375013911194599104821539459364727754051916283563836293265532364128416648359788497681017412463668610285034031982421875 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G011082E2AtanDown * q11EdgeS005G011082E2AtanP6) = N3.frac (6615996819641474859981610376375013911194599104821539459364727754051916283563836293265532364128416648359788497681017412463668610285034031982421875) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (6615996819641474859981610376375013911194599104821539459364727754051916283563836293265532364128416648359788497681017412463668610285034031982421875 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (6615996819641474859981610376375013911194599104821539459364727754051916283563836293265532364128416648359788497681017412463668610285034031982421875 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G011082E2AtanDown * q11EdgeS005G011082E2AtanP6) / (13 : Rat)) = N3.frac (6615996819641474859981610376375013911194599104821539459364727754051916283563836293265532364128416648359788497681017412463668610285034031982421875) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((245759619893217773155038796668843626446302639034432985164796272401787088962858390163023389286771367109014120151535970928690058711553435 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (6615996819641474859981610376375013911194599104821539459364727754051916283563836293265532364128416648359788497681017412463668610285034031982421875 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (3862366948794059391206473238941043739738770151920411818833191963202513989023304112775837377458379306308883467389076283803611744077617396285988814266670612329905 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G011082E2AtanDown * q11EdgeS005G011082E2AtanH0) - ((q11EdgeS005G011082E2AtanDown * q11EdgeS005G011082E2AtanP6) / (13 : Rat))) = N3.frac (3862366948794059391206473238941043739738770151920411818833191963202513989023304112775837377458379306308883467389076283803611744077617396285988814266670612329905) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((245759619893217773155038796668843626446302639034432985164796272401787088962858390163023389286771367109014120151535970928690058711553435 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (6615996819641474859981610376375013911194599104821539459364727754051916283563836293265532364128416648359788497681017412463668610285034031982421875 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (3862366948803229162798496323096978251720425921201327533192474616893193501690420068744856854560845334165565452863702950661397634211292040979843871434998249048655 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G011082E2AtanDown * q11EdgeS005G011082E2AtanH0) + ((q11EdgeS005G011082E2AtanDown * q11EdgeS005G011082E2AtanP6) / (13 : Rat))) = N3.frac (3862366948803229162798496323096978251720425921201327533192474616893193501690420068744856854560845334165565452863702950661397634211292040979843871434998249048655) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((34513245449 : Int) * 1099511627776 - (138052981795 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G011082E2AtanUp - q11EdgeS005G011082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((3862366948803229162798496323096978251720425921201327533192474616893193501690420068744856854560845334165565452863702950661397634211292040979843871434998249048655 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (3862366948831352995488293097109495061163632556449816653859743341991283646739685042739884123032509171848064452031881831483870386476957131792738579597322617244239 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G011082E2AtanDown * q11EdgeS005G011082E2AtanH0) + ((q11EdgeS005G011082E2AtanDown * q11EdgeS005G011082E2AtanP6) / (13 : Rat))) + (q11EdgeS005G011082E2AtanUp - q11EdgeS005G011082E2AtanDown)) = N3.frac (3862366948831352995488293097109495061163632556449816653859743341991283646739685042739884123032509171848064452031881831483870386476957131792738579597322617244239) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G011082E2AtanSeries.lo = N3.frac (3862366948794059391206473238941043739738770151920411818833191963202513989023304112775837377458379306308883467389076283803611744077617396285988814266670612329905) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e7aec9e6830e4be5
  have hBridge52 : q11EdgeS005G011082E2AtanSeries.hi = N3.frac (3862366948831352995488293097109495061163632556449816653859743341991283646739685042739884123032509171848064452031881831483870386476957131792738579597322617244239) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_25067efc83768b05
  have hInt53 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (3862366948794059391206473238941043739738770151920411818833191963202513989023304112775837377458379306308883467389076283803611744077617396285988814266670612329905 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (3862366948794059391206473238941043739738770151920411818833191963202513989023304112775837377458379306308883467389076283803611744077617396285988814266670612329905 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G011082E2AtanDown * q11EdgeS005G011082E2AtanH0) - ((q11EdgeS005G011082E2AtanDown * q11EdgeS005G011082E2AtanP6) / (13 : Rat))) = q11EdgeS005G011082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (3862366948831352995488293097109495061163632556449816653859743341991283646739685042739884123032509171848064452031881831483870386476957131792738579597322617244239 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (3862366948831352995488293097109495061163632556449816653859743341991283646739685042739884123032509171848064452031881831483870386476957131792738579597322617244239 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G011082E2AtanDown * q11EdgeS005G011082E2AtanH0) + ((q11EdgeS005G011082E2AtanDown * q11EdgeS005G011082E2AtanP6) / (13 : Rat))) + (q11EdgeS005G011082E2AtanUp - q11EdgeS005G011082E2AtanDown)) = q11EdgeS005G011082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_793cd677a5189d13 : q11EdgeS005G011082E2AtanShifted.lo = N3.frac (11330136202612367466546803790700714139000069392498792885540123880604505471729760371299813798775862243231718714119349821281588893114696347775019151631810908388578482641016107109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G011082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5f6436a2984a7f57 : q11EdgeS005G011082E2AtanShifted.hi = N3.frac (11330136202630150442846443654300734382113586379669425710806838715818293111792568546680495802199431258365560731552595036565532962802540939407756302456165427534728947514538545051) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G011082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082E2AtanShifted_exact : atanS q11EdgeS005G011082E2AtanReduced = q11EdgeS005G011082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G011082E2AtanReduced q11EdgeS005G011082E2AtanRatio q11EdgeS005G011082E2AtanIndex q11EdgeS005G011082E2AtanSeries q11EdgeS005G011082E2AtanShifted
    q11EdgeS005G011082E2AtanIndex_exact q11EdgeS005G011082E2AtanRatio_exact q11EdgeS005G011082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G011082E2AtanSeries.lo = N3.frac (3862366948794059391206473238941043739738770151920411818833191963202513989023304112775837377458379306308883467389076283803611744077617396285988814266670612329905) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e7aec9e6830e4be5
  have hBridge9 : q11EdgeS005G011082E2AtanSeries.hi = N3.frac (3862366948831352995488293097109495061163632556449816653859743341991283646739685042739884123032509171848064452031881831483870386476957131792738579597322617244239) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_25067efc83768b05
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (3862366948794059391206473238941043739738770151920411818833191963202513989023304112775837377458379306308883467389076283803611744077617396285988814266670612329905 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (11330136202612367466546803790700714139000069392498792885540123880604505471729760371299813798775862243231718714119349821281588893114696347775019151631810908388578482641016107109 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G011082E2AtanSeries.lo) = N3.frac (11330136202612367466546803790700714139000069392498792885540123880604505471729760371299813798775862243231718714119349821281588893114696347775019151631810908388578482641016107109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (3862366948831352995488293097109495061163632556449816653859743341991283646739685042739884123032509171848064452031881831483870386476957131792738579597322617244239 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (11330136202630150442846443654300734382113586379669425710806838715818293111792568546680495802199431258365560731552595036565532962802540939407756302456165427534728947514538545051 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G011082E2AtanSeries.hi) = N3.frac (11330136202630150442846443654300734382113586379669425710806838715818293111792568546680495802199431258365560731552595036565532962802540939407756302456165427534728947514538545051) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G011082E2AtanShifted.lo = N3.frac (11330136202612367466546803790700714139000069392498792885540123880604505471729760371299813798775862243231718714119349821281588893114696347775019151631810908388578482641016107109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_793cd677a5189d13
  have hBridge21 : q11EdgeS005G011082E2AtanShifted.hi = N3.frac (11330136202630150442846443654300734382113586379669425710806838715818293111792568546680495802199431258365560731552595036565532962802540939407756302456165427534728947514538545051) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5f6436a2984a7f57
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (11330136202612367466546803790700714139000069392498792885540123880604505471729760371299813798775862243231718714119349821281588893114696347775019151631810908388578482641016107109 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (11330136202612367466546803790700714139000069392498792885540123880604505471729760371299813798775862243231718714119349821281588893114696347775019151631810908388578482641016107109 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G011082E2AtanSeries.lo) = q11EdgeS005G011082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (11330136202630150442846443654300734382113586379669425710806838715818293111792568546680495802199431258365560731552595036565532962802540939407756302456165427534728947514538545051 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (11330136202630150442846443654300734382113586379669425710806838715818293111792568546680495802199431258365560731552595036565532962802540939407756302456165427534728947514538545051 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G011082E2AtanSeries.hi) = q11EdgeS005G011082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G011082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_a5d4bfc8b71d7053 : q11EdgeS005G011082E2AtanPositive.lo = N3.frac (11330136202612367466546803790700714139000069392498792885540123880604505471729760371299813798775862243231718714119349821281588893114696347775019151631810908388578482641016107109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G011082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d17f3e435d5a3807 : q11EdgeS005G011082E2AtanPositive.hi = N3.frac (11330136202630150442846443654300734382113586379669425710806838715818293111792568546680495802199431258365560731552595036565532962802540939407756302456165427534728947514538545051) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G011082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082E2AtanPositive_exact : atanP q11EdgeS005G011082E2AtanMagnitude = q11EdgeS005G011082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G011082E2AtanMagnitude q11EdgeS005G011082E2AtanReduced q11EdgeS005G011082E2AtanShifted q11EdgeS005G011082E2AtanPositive
    q11EdgeS005G011082E2AtanReduced_exact q11EdgeS005G011082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G011082E2AtanMagnitude = N3.frac (822067591811483880151) (850490831612500000000) := by simp only [q11EdgeS005G011082E2AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (850490831612500000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (822067591811483880151 : Int) * 1 ≤ (1 : Int) * 850490831612500000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G011082E2AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G011082E2AtanShifted.lo = N3.frac (11330136202612367466546803790700714139000069392498792885540123880604505471729760371299813798775862243231718714119349821281588893114696347775019151631810908388578482641016107109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_793cd677a5189d13
  have hBridge10 : q11EdgeS005G011082E2AtanShifted.hi = N3.frac (11330136202630150442846443654300734382113586379669425710806838715818293111792568546680495802199431258365560731552595036565532962802540939407756302456165427534728947514538545051) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5f6436a2984a7f57
  have hBridge11 : q11EdgeS005G011082E2AtanPositive.lo = N3.frac (11330136202612367466546803790700714139000069392498792885540123880604505471729760371299813798775862243231718714119349821281588893114696347775019151631810908388578482641016107109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a5d4bfc8b71d7053
  have hBridge12 : q11EdgeS005G011082E2AtanPositive.hi = N3.frac (11330136202630150442846443654300734382113586379669425710806838715818293111792568546680495802199431258365560731552595036565532962802540939407756302456165427534728947514538545051) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d17f3e435d5a3807
  have hInt13 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (11330136202612367466546803790700714139000069392498792885540123880604505471729760371299813798775862243231718714119349821281588893114696347775019151631810908388578482641016107109 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (11330136202612367466546803790700714139000069392498792885540123880604505471729760371299813798775862243231718714119349821281588893114696347775019151631810908388578482641016107109 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G011082E2AtanShifted.lo = q11EdgeS005G011082E2AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt19 : (11330136202630150442846443654300734382113586379669425710806838715818293111792568546680495802199431258365560731552595036565532962802540939407756302456165427534728947514538545051 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (11330136202630150442846443654300734382113586379669425710806838715818293111792568546680495802199431258365560731552595036565532962802540939407756302456165427534728947514538545051 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G011082E2AtanShifted.hi = q11EdgeS005G011082E2AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G011082E2AtanValue_exact : atanI q11EdgeS005G011082E2AtanArgument = q11EdgeS005G011082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G011082E2AtanArgument q11EdgeS005G011082E2AtanMagnitude q11EdgeS005G011082E2AtanPositive q11EdgeS005G011082E2AtanValue
    q11EdgeS005G011082E2AtanMagnitude_exact q11EdgeS005G011082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G011082E2AtanArgument = N3.frac (-822067591811483880151) (850490831612500000000) := by simp only [q11EdgeS005G011082E2AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (850490831612500000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-822067591811483880151 : Int) * 1 < (0 : Int) * 850490831612500000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G011082E2AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G011082E2AtanPositive.lo = N3.frac (11330136202612367466546803790700714139000069392498792885540123880604505471729760371299813798775862243231718714119349821281588893114696347775019151631810908388578482641016107109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a5d4bfc8b71d7053
  have hBridge10 : q11EdgeS005G011082E2AtanPositive.hi = N3.frac (11330136202630150442846443654300734382113586379669425710806838715818293111792568546680495802199431258365560731552595036565532962802540939407756302456165427534728947514538545051) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d17f3e435d5a3807
  have hBridge11 : (-q11EdgeS005G011082E2AtanPositive.hi) = N3.frac (-11330136202630150442846443654300734382113586379669425710806838715818293111792568546680495802199431258365560731552595036565532962802540939407756302456165427534728947514538545051) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (11330136202630150442846443654300734382113586379669425710806838715818293111792568546680495802199431258365560731552595036565532962802540939407756302456165427534728947514538545051) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : (-844871254203 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (-11330136202630150442846443654300734382113586379669425710806838715818293111792568546680495802199431258365560731552595036565532962802540939407756302456165427534728947514538545051 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2991712959006565936844143100837251335816770114164684840461803965570920497403855602450782312303086085042658797050682428343217775598802779014874977659843123342454905480281063424 rfl
  have hInt14 : (-11330136202630150442846443654300734382113586379669425710806838715818293111792568546680495802199431258365560731552595036565532962802540939407756302456165427534728947514538545051 : Int) * 1099511627776 < ((-844871254203 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 11753275034261605116630269888522669045343093982236300503765682002018114188501000930020907818578949190843510271601911911517801356512137973993843374866501068657545094519718936575 rfl
  have hBridge15 : (rdn (-q11EdgeS005G011082E2AtanPositive.hi)) = N3.frac (-844871254203) 1099511627776 := root129_rdn_cert (-844871254203 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G011082E2AtanPositive.lo) = N3.frac (-11330136202612367466546803790700714139000069392498792885540123880604505471729760371299813798775862243231718714119349821281588893114696347775019151631810908388578482641016107109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (11330136202612367466546803790700714139000069392498792885540123880604505471729760371299813798775862243231718714119349821281588893114696347775019151631810908388578482641016107109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((-844871254201 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (-11330136202612367466546803790700714139000069392498792885540123880604505471729760371299813798775862243231718714119349821281588893114696347775019151631810908388578482641016107109 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 7799314183657450432806599003771647866866712390787109314153571081829693601953157119256264814708865902007705803410986188306185790516676299240614236019154208648220609948644540415 rfl
  have hInt19 : (-11330136202612367466546803790700714139000069392498792885540123880604505471729760371299813798775862243231718714119349821281588893114696347775019151631810908388578482641016107109 : Int) * 1099511627776 ≤ (-844871254201 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 6945673809610720620667813985588272514293151705613876030073914885759341083951699413215425316173169373878463265241608151554833341594264453768104116507189983351779390051355459584 rfl
  have hBridge20 : (rup (-q11EdgeS005G011082E2AtanPositive.lo)) = N3.frac (-844871254201) 1099511627776 := root129_rup_cert (-844871254201 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G011082E2AtanValue.lo = N3.frac (-844871254203) (1099511627776) := by simp only [q11EdgeS005G011082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G011082E2AtanValue.hi = N3.frac (-844871254201) (1099511627776) := by simp only [q11EdgeS005G011082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-844871254203 : Int) * 1099511627776 = (-844871254203 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G011082E2AtanPositive.hi)) = q11EdgeS005G011082E2AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-844871254201 : Int) * 1099511627776 = (-844871254201 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G011082E2AtanPositive.lo)) = q11EdgeS005G011082E2AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G011082E2 : EV := ⟨⟨((-147119519569 : Rat) / 549755813888), ((-294239039133 : Rat) / 1099511627776)⟩, ⟨((990527388817 : Rat) / 2199023255552), ((990527388819 : Rat) / 2199023255552)⟩, ⟨((-844871254203 : Rat) / 1099511627776), ((-844871254201 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G011082E2AtU_exact : edge q11EdgeS005G011082E2U q11EdgeS005G011082Y = q11EdgeS005G011082E2 := by
  refine q11Edge082_exact q11EdgeS005G011082E2U q11EdgeS005G011082Y q11EdgeS005G011082E2LogArgument q11EdgeS005G011082E2AtanArgument q11EdgeS005G011082E2LogValue q11EdgeS005G011082E2AtanValue q11EdgeS005G011082E2
    q11EdgeS005G011082E2LogArgument_exact q11EdgeS005G011082E2AtanArgument_exact q11EdgeS005G011082E2LogValue_exact q11EdgeS005G011082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G011082E2U = N3.frac (-822067591811483880151) (753885727751597005000) := by simp only [q11EdgeS005G011082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (-822067591811483880151 : Int) * 1 < (0 : Int) * 753885727751597005000 := by decide +kernel
  have hBridge19 : q11EdgeS005G011082E2U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (150777145550319401 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 150777145550319401 ≤ (170098166322500000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G011082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G011082E2LogValue.lo = N3.frac (990527388817) (1099511627776) := by simp only [q11EdgeS005G011082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G011082E2LogValue.hi = N3.frac (990527388819) (1099511627776) := by simp only [q11EdgeS005G011082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (990527388817 : Int) * (2199023255552 : Int) = (990527388817 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082E2LogValue.lo) = N3.frac (990527388817) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (990527388819 : Int) * (2199023255552 : Int) = (990527388819 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082E2LogValue.hi) = N3.frac (990527388819) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G011082E2AtanValue.lo = N3.frac (-844871254203) (1099511627776) := by simp only [q11EdgeS005G011082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G011082E2AtanValue.hi = N3.frac (-844871254201) (1099511627776) := by simp only [q11EdgeS005G011082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((990527388819 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1208495866733 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082E2LogValue.hi) - (1 : Rat)) = N3.frac (-1208495866733) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (753885727751597005000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1657812247354505599102232821760000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-822067591811483880151 : Int) * (-1208495866733 : Int) * (1657812247354505599102232821760000 : Int) = (993465286879329265285940639916683 : Int) * 753885727751597005000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G011082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082E2LogValue.hi) - (1 : Rat))) = N3.frac (993465286879329265285940639916683) (1657812247354505599102232821760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (150777145550319401 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (5180663272982829997194477568 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (170098166322500000 : Int) * (-844871254203 : Int) * (5180663272982829997194477568 : Int) = (-4490970347453783474327109375 : Int) * 150777145550319401 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G011082Y * q11EdgeS005G011082E2AtanValue.lo) = N3.frac (-4490970347453783474327109375) (5180663272982829997194477568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1657812247354505599102232821760000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (5180663272982829997194477568 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (1657812247354505599102232821760000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((993465286879329265285940639916683 : Int) * 5180663272982829997194477568 + (-4490970347453783474327109375 : Int) * 1657812247354505599102232821760000) * (1657812247354505599102232821760000 : Int) = (-443645224305881446498734360083317 : Int) * 1657812247354505599102232821760000 * 5180663272982829997194477568 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G011082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS005G011082Y * q11EdgeS005G011082E2AtanValue.lo)) = N3.frac (-443645224305881446498734360083317) (1657812247354505599102232821760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((990527388817 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1208495866735 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082E2LogValue.lo) - (1 : Rat)) = N3.frac (-1208495866735) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (753885727751597005000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (331562449470901119820446564352000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-822067591811483880151 : Int) * (-1208495866735 : Int) * (331562449470901119820446564352000 : Int) = (198693057376194680093912721535397 : Int) * 753885727751597005000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G011082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082E2LogValue.lo) - (1 : Rat))) = N3.frac (198693057376194680093912721535397) (331562449470901119820446564352000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (150777145550319401 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (5180663272982829997194477568 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (170098166322500000 : Int) * (-844871254201 : Int) * (5180663272982829997194477568 : Int) = (-4490970347443152338931953125 : Int) * 150777145550319401 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G011082Y * q11EdgeS005G011082E2AtanValue.hi) = N3.frac (-4490970347443152338931953125) (5180663272982829997194477568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (331562449470901119820446564352000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (5180663272982829997194477568 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (331562449470901119820446564352000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((198693057376194680093912721535397 : Int) * 5180663272982829997194477568 + (-4490970347443152338931953125 : Int) * 331562449470901119820446564352000) * (331562449470901119820446564352000 : Int) = (-88729044860167069597732278464603 : Int) * 331562449470901119820446564352000 * 5180663272982829997194477568 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G011082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS005G011082Y * q11EdgeS005G011082E2AtanValue.hi)) = N3.frac (-88729044860167069597732278464603) (331562449470901119820446564352000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1657812247354505599102232821760000 : Nat) := by decide +kernel
  have hInt79 : (-294239039138 : Int) * 1657812247354505599102232821760000 ≤ (-443645224305881446498734360083317 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-443645224305881446498734360083317 : Int) * 1099511627776 < ((-294239039138 : Int)+1) * 1657812247354505599102232821760000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G011082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS005G011082Y * q11EdgeS005G011082E2AtanValue.lo))) = N3.frac (-294239039138) 1099511627776 := root129_rdn_cert (-294239039138 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (331562449470901119820446564352000 : Nat) := by decide +kernel
  have hInt83 : ((-294239039133 : Int)-1) * 331562449470901119820446564352000 < (-88729044860167069597732278464603 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-88729044860167069597732278464603 : Int) * 1099511627776 ≤ (-294239039133 : Int) * 331562449470901119820446564352000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G011082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS005G011082Y * q11EdgeS005G011082E2AtanValue.hi))) = N3.frac (-294239039133) 1099511627776 := root129_rup_cert (-294239039133 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G011082E2.g.lo = N3.frac (-147119519569) (549755813888) := by simp only [q11EdgeS005G011082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-294239039138 : Int) * 549755813888 = (-147119519569 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G011082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS005G011082Y * q11EdgeS005G011082E2AtanValue.lo))) = q11EdgeS005G011082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G011082E2.g.hi = N3.frac (-294239039133) (1099511627776) := by simp only [q11EdgeS005G011082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-294239039133 : Int) * 1099511627776 = (-294239039133 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G011082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS005G011082Y * q11EdgeS005G011082E2AtanValue.hi))) = q11EdgeS005G011082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G011082E2.l.lo = N3.frac (990527388817) (2199023255552) := by simp only [q11EdgeS005G011082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (990527388817 : Int) * 2199023255552 = (990527388817 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082E2LogValue.lo) = q11EdgeS005G011082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G011082E2.l.hi = N3.frac (990527388819) (2199023255552) := by simp only [q11EdgeS005G011082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (990527388819 : Int) * 2199023255552 = (990527388819 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082E2LogValue.hi) = q11EdgeS005G011082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G011082E2.a.lo = N3.frac (-844871254203) (1099511627776) := by simp only [q11EdgeS005G011082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-844871254203 : Int) * 1099511627776 = (-844871254203 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G011082E2AtanValue.lo = q11EdgeS005G011082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G011082E2.a.hi = N3.frac (-844871254201) (1099511627776) := by simp only [q11EdgeS005G011082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-844871254201 : Int) * 1099511627776 = (-844871254201 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G011082E2AtanValue.hi = q11EdgeS005G011082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G011082E2_exact : edge (q11EdgeS005G011082X - 2) q11EdgeS005G011082Y = q11EdgeS005G011082E2 := by
  rw [q11EdgeS005G011082E2U_exact]
  exact q11EdgeS005G011082E2AtU_exact

end Li2Lean.P0.Q11Data
end
