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

def q11EdgeS005G011082F01U : Rat := ((1816532455319105637349 : Rat) / 753885727751597005000)
def q11EdgeS005G011082F01LogArgument : Rat := ((4023124815884580348087821981377911503747801 : Rat) / 568343690507555038615793327924970025000000)
def q11EdgeS005G011082F01AtanArgument : Rat := ((1816532455319105637349 : Rat) / 850490831612500000000)
theorem q11EdgeS005G011082F01U_exact : q11EdgeS005G011082X + frequencyEdge 1 = q11EdgeS005G011082F01U := by
  have hBridge1 : q11EdgeS005G011082X = N3.frac (685703863691710129849) (753885727751597005000) := by simp only [q11EdgeS005G011082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (753885727751597005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (753885727751597005000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((685703863691710129849 : Int) * 2 + (3 : Int) * 753885727751597005000) * (753885727751597005000 : Int) = (1816532455319105637349 : Int) * 753885727751597005000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G011082X + frequencyEdge 1) = N3.frac (1816532455319105637349) (753885727751597005000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G011082F01U = N3.frac (1816532455319105637349) (753885727751597005000) := by simp only [q11EdgeS005G011082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (753885727751597005000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (753885727751597005000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1816532455319105637349 : Int) * 753885727751597005000 = (1816532455319105637349 : Int) * 753885727751597005000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G011082X + frequencyEdge 1) = q11EdgeS005G011082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G011082F01LogArgument_exact : q11EdgeS005G011082F01U ^ 2 + q11EdgeS005G011082Y ^ 2 = q11EdgeS005G011082F01LogArgument := by
  have hBridge1 : q11EdgeS005G011082F01U = N3.frac (1816532455319105637349) (753885727751597005000) := by simp only [q11EdgeS005G011082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (753885727751597005000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (753885727751597005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (568343690507555038615793327924970025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1816532455319105637349 : Int) * (1816532455319105637349 : Int) * (568343690507555038615793327924970025000000 : Int) = (3299790161227658518737665731377911503747801 : Int) * 753885727751597005000 * 753885727751597005000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G011082F01U * q11EdgeS005G011082F01U) = N3.frac (3299790161227658518737665731377911503747801) (568343690507555038615793327924970025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082F01U ^ 2) = (q11EdgeS005G011082F01U * q11EdgeS005G011082F01U) := pow_two q11EdgeS005G011082F01U
  have hBridge8 : (q11EdgeS005G011082F01U ^ 2) = N3.frac (3299790161227658518737665731377911503747801) (568343690507555038615793327924970025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((3299790161227658518737665731377911503747801 : Int) * 22733747620302201544631733116998801 + (28933386186276873174006250000000000 : Int) * 568343690507555038615793327924970025000000) * (568343690507555038615793327924970025000000 : Int) = (4023124815884580348087821981377911503747801 : Int) * 568343690507555038615793327924970025000000 * 22733747620302201544631733116998801 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G011082F01U ^ 2) + (q11EdgeS005G011082Y ^ 2)) = N3.frac (4023124815884580348087821981377911503747801) (568343690507555038615793327924970025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G011082F01LogArgument = N3.frac (4023124815884580348087821981377911503747801) (568343690507555038615793327924970025000000) := by simp only [q11EdgeS005G011082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (568343690507555038615793327924970025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (568343690507555038615793327924970025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4023124815884580348087821981377911503747801 : Int) * 568343690507555038615793327924970025000000 = (4023124815884580348087821981377911503747801 : Int) * 568343690507555038615793327924970025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G011082F01U ^ 2) + (q11EdgeS005G011082Y ^ 2)) = q11EdgeS005G011082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G011082F01AtanArgument_exact : q11EdgeS005G011082F01U / q11EdgeS005G011082Y = q11EdgeS005G011082F01AtanArgument := by
  have hBridge1 : q11EdgeS005G011082F01U = N3.frac (1816532455319105637349) (753885727751597005000) := by simp only [q11EdgeS005G011082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G011082Y = N3.frac (170098166322500000) (150777145550319401) := by simp only [q11EdgeS005G011082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (753885727751597005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (150777145550319401 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (850490831612500000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (170098166322500000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1816532455319105637349 : Int) * 150777145550319401 * (850490831612500000000 : Int) = (1816532455319105637349 : Int) * 753885727751597005000 * (170098166322500000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G011082F01U / q11EdgeS005G011082Y) = N3.frac (1816532455319105637349) (850490831612500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G011082F01AtanArgument = N3.frac (1816532455319105637349) (850490831612500000000) := by simp only [q11EdgeS005G011082F01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (850490831612500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (850490831612500000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1816532455319105637349 : Int) * 850490831612500000000 = (1816532455319105637349 : Int) * 850490831612500000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G011082F01U / q11EdgeS005G011082Y) = q11EdgeS005G011082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G011082F01LogK : Int := 3
def q11EdgeS005G011082F01LogDown : Rat := ((972886782447 : Rat) / 1099511627776)
def q11EdgeS005G011082F01LogUp : Rat := ((60805423903 : Rat) / 68719476736)
def q11EdgeS005G011082F01LogY : Rat := ((-126624845329 : Rat) / 2072398410223)
theorem q11EdgeS005G011082F01LogK_exact : logRed q11EdgeS005G011082F01LogArgument = q11EdgeS005G011082F01LogK := by
  have hBridge1 : q11EdgeS005G011082F01LogArgument = N3.frac (4023124815884580348087821981377911503747801) (568343690507555038615793327924970025000000) := by simp only [q11EdgeS005G011082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (568343690507555038615793327924970025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-169994375004309398137836369971735075907799 : Int) * 4023124815884580348087821981377911503747801 + (1203336291161897402735069835012066509880033 : Int) * 568343690507555038615793327924970025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G011082F01LogArgument.num = (4023124815884580348087821981377911503747801 : Int) ∧ q11EdgeS005G011082F01LogArgument.den = (568343690507555038615793327924970025000000 : Nat) := N3.canonical hInt2 (-169994375004309398137836369971735075907799) (1203336291161897402735069835012066509880033) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4023124815884580348087821981377911503747801 := by decide +kernel
  have hInt6 : (4023124815884580348087821981377911503747801 : Nat) < 2 ^ (141 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 4023124815884580348087821981377911503747801 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 568343690507555038615793327924970025000000 := by decide +kernel
  have hInt9 : (568343690507555038615793327924970025000000 : Nat) < 2 ^ (138 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 568343690507555038615793327924970025000000 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (568343690507555038615793327924970025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4546749524060440308926346623399760200000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4023124815884580348087821981377911503747801 : Int) * 1 * (4546749524060440308926346623399760200000000 : Int) = (4023124815884580348087821981377911503747801 : Int) * 568343690507555038615793327924970025000000 * (8 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G011082F01LogArgument / pow2z (3 : Int)) = N3.frac (4023124815884580348087821981377911503747801) (4546749524060440308926346623399760200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (4546749524060440308926346623399760200000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (4023124815884580348087821981377911503747801 : Int) * 3 ≤ (4 : Int) * 4546749524060440308926346623399760200000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G011082F01LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (4546749524060440308926346623399760200000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 4546749524060440308926346623399760200000000 ≤ (4023124815884580348087821981377911503747801 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G011082F01LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (141 : Int) - 138 = 3 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G011082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G011082F01LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4023124815884580348087821981377911503747801 : Int) - (Nat.log2 568343690507555038615793327924970025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G011082F01LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS005G011082F01LogDown_exact : rdn (q11EdgeS005G011082F01LogArgument / pow2z q11EdgeS005G011082F01LogK) = q11EdgeS005G011082F01LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G011082F01LogK = pow2z (3 : Int) := by simp only [q11EdgeS005G011082F01LogK]
  have hBridge8 : pow2z q11EdgeS005G011082F01LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082F01LogArgument = N3.frac (4023124815884580348087821981377911503747801) (568343690507555038615793327924970025000000) := by simp only [q11EdgeS005G011082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (568343690507555038615793327924970025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4546749524060440308926346623399760200000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4023124815884580348087821981377911503747801 : Int) * 1 * (4546749524060440308926346623399760200000000 : Int) = (4023124815884580348087821981377911503747801 : Int) * 568343690507555038615793327924970025000000 * (8 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G011082F01LogArgument / pow2z q11EdgeS005G011082F01LogK) = N3.frac (4023124815884580348087821981377911503747801) (4546749524060440308926346623399760200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (4546749524060440308926346623399760200000000 : Nat) := by decide +kernel
  have hInt17 : (972886782447 : Int) * 4546749524060440308926346623399760200000000 ≤ (4023124815884580348087821981377911503747801 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (4023124815884580348087821981377911503747801 : Int) * 1099511627776 < ((972886782447 : Int)+1) * 4546749524060440308926346623399760200000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G011082F01LogArgument / pow2z q11EdgeS005G011082F01LogK)) = N3.frac (972886782447) 1099511627776 := root129_rdn_cert (972886782447 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G011082F01LogDown = N3.frac (972886782447) (1099511627776) := by simp only [q11EdgeS005G011082F01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (972886782447 : Int) * 1099511627776 = (972886782447 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G011082F01LogArgument / pow2z q11EdgeS005G011082F01LogK)) = q11EdgeS005G011082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G011082F01LogUp_exact : rup (q11EdgeS005G011082F01LogArgument / pow2z q11EdgeS005G011082F01LogK) = q11EdgeS005G011082F01LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G011082F01LogK = pow2z (3 : Int) := by simp only [q11EdgeS005G011082F01LogK]
  have hBridge8 : pow2z q11EdgeS005G011082F01LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082F01LogArgument = N3.frac (4023124815884580348087821981377911503747801) (568343690507555038615793327924970025000000) := by simp only [q11EdgeS005G011082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (568343690507555038615793327924970025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4546749524060440308926346623399760200000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4023124815884580348087821981377911503747801 : Int) * 1 * (4546749524060440308926346623399760200000000 : Int) = (4023124815884580348087821981377911503747801 : Int) * 568343690507555038615793327924970025000000 * (8 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G011082F01LogArgument / pow2z q11EdgeS005G011082F01LogK) = N3.frac (4023124815884580348087821981377911503747801) (4546749524060440308926346623399760200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (4546749524060440308926346623399760200000000 : Nat) := by decide +kernel
  have hInt17 : ((972886782448 : Int)-1) * 4546749524060440308926346623399760200000000 < (4023124815884580348087821981377911503747801 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (4023124815884580348087821981377911503747801 : Int) * 1099511627776 ≤ (972886782448 : Int) * 4546749524060440308926346623399760200000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G011082F01LogArgument / pow2z q11EdgeS005G011082F01LogK)) = N3.frac (972886782448) 1099511627776 := root129_rup_cert (972886782448 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G011082F01LogUp = N3.frac (60805423903) (68719476736) := by simp only [q11EdgeS005G011082F01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (972886782448 : Int) * 68719476736 = (60805423903 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G011082F01LogArgument / pow2z q11EdgeS005G011082F01LogK)) = q11EdgeS005G011082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G011082F01LogY_exact : logCoordinate q11EdgeS005G011082F01LogDown = q11EdgeS005G011082F01LogY := by
  have hBridge1 : q11EdgeS005G011082F01LogDown = N3.frac (972886782447) (1099511627776) := by simp only [q11EdgeS005G011082F01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((972886782447 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-126624845329 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G011082F01LogDown - (1 : Rat)) = N3.frac (-126624845329) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((972886782447 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2072398410223 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G011082F01LogDown + (1 : Rat)) = N3.frac (2072398410223) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2072398410223 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2072398410223 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-126624845329 : Int) * 1099511627776 * (2072398410223 : Int) = (-126624845329 : Int) * 1099511627776 * (2072398410223 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G011082F01LogDown - (1 : Rat)) / (q11EdgeS005G011082F01LogDown + (1 : Rat))) = N3.frac (-126624845329) (2072398410223) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G011082F01LogDown = ((q11EdgeS005G011082F01LogDown - (1 : Rat)) / (q11EdgeS005G011082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G011082F01LogDown = N3.frac (-126624845329) (2072398410223) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G011082F01LogY = N3.frac (-126624845329) (2072398410223) := by simp only [q11EdgeS005G011082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2072398410223 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2072398410223 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-126624845329 : Int) * 2072398410223 = (-126624845329 : Int) * 2072398410223 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G011082F01LogDown = q11EdgeS005G011082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G011082F01LogH0 : Rat := ((5069639389746240676488662318109708465086419649730621967383100841448936120281346125786370684375149246191089341015440462301628652 : Rat) / 5063324290806218565647864331613133052397205412786555745809282403795429452049292606411811511092257902374413580581188852100383785)
def q11EdgeS005G011082F01LogH1 : Rat := ((393860387063336669406318666498085376335871017214977808886606682364726240271798322408908259592223301987 : Rat) / 1178933320970051272058848959137528692396044343635921555149556484502171992682707155247226945274117766665)
def q11EdgeS005G011082F01LogH2 : Rat := ((55046874367797153925837202591195027682545915017780091783415349583259463641952 : Rat) / 274500248348139427175600486503887758629734879858045968006311960227157055249385)
def q11EdgeS005G011082F01LogH3 : Rat := ((1831433933201470756647535196423256023259814093872815 : Rat) / 12782807136401968976839724051912657369958100809434613)
def q11EdgeS005G011082F01LogH4 : Rat := ((47387491540734334258071188 : Rat) / 425188681898786961300063171)
def q11EdgeS005G011082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G011082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G011082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G011082F01LogP1 : Rat := ((16033851454593173118241 : Rat) / 4294835170694817790909729)
def q11EdgeS005G011082F01LogP2 : Rat := ((257084392467959613445116197893031751366934081 : Rat) / 18445609143437184670764392571302535887385426853441)
def q11EdgeS005G011082F01LogP3 : Rat := ((4122052960125596447181566956376231446939670180287549477006665671521 : Rat) / 79220850894123932806811107216129223269764756091788158154779786501344027489)
def q11EdgeS005G011082F01LogP4 : Rat := ((66092384850619889625171646025066074283964371395441494817445514318313484848652281799314561 : Rat) / 340240496672453469569653379260470041095539493112820073636235637662964500052729337733687430093540481)
def q11EdgeS005G011082F01LogP5 : Rat := ((1059715480974643516081704340529357305561561261314075308134611680292214884642682381728191892034460962324806007201 : Rat) / 1461276851603526281572255218358768557690391172521372509613068514803875743737169583380032182133407764033019792375523478239649)
def q11EdgeS005G011082F01LogP6 : Rat := ((16991320606080192013756297927482303557265384705774365474961660609568423296387108845932686612340017185974724837279479120210825870453441 : Rat) / 6275943216389016724054530624124645336203319142720557490903300394882152908884701597556891278812011535757619610394803292434989349596908606891187645121)
theorem q11EdgeS005G011082F01LogH6_exact : hsum (q11EdgeS005G011082F01LogY ^ 2) 6 0 = q11EdgeS005G011082F01LogH6 := by
  have hBridge1 : q11EdgeS005G011082F01LogY = N3.frac (-126624845329) (2072398410223) := by simp only [q11EdgeS005G011082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2072398410223 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2072398410223 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4294835170694817790909729 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-126624845329 : Int) * (-126624845329 : Int) * (4294835170694817790909729 : Int) = (16033851454593173118241 : Int) * 2072398410223 * 2072398410223 := by decide +kernel
  have hBridge6 : (q11EdgeS005G011082F01LogY * q11EdgeS005G011082F01LogY) = N3.frac (16033851454593173118241) (4294835170694817790909729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082F01LogY ^ 2) = (q11EdgeS005G011082F01LogY * q11EdgeS005G011082F01LogY) := pow_two q11EdgeS005G011082F01LogY
  have hBridge8 : (q11EdgeS005G011082F01LogY ^ 2) = N3.frac (16033851454593173118241) (4294835170694817790909729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082F01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G011082F01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G011082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G011082F01LogH5_exact : hsum (q11EdgeS005G011082F01LogY ^ 2) 5 1 = q11EdgeS005G011082F01LogH5 := by
  have hBridge1 : q11EdgeS005G011082F01LogY = N3.frac (-126624845329) (2072398410223) := by simp only [q11EdgeS005G011082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2072398410223 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2072398410223 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4294835170694817790909729 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-126624845329 : Int) * (-126624845329 : Int) * (4294835170694817790909729 : Int) = (16033851454593173118241 : Int) * 2072398410223 * 2072398410223 := by decide +kernel
  have hBridge6 : (q11EdgeS005G011082F01LogY * q11EdgeS005G011082F01LogY) = N3.frac (16033851454593173118241) (4294835170694817790909729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082F01LogY ^ 2) = (q11EdgeS005G011082F01LogY * q11EdgeS005G011082F01LogY) := pow_two q11EdgeS005G011082F01LogY
  have hBridge8 : (q11EdgeS005G011082F01LogY ^ 2) = N3.frac (16033851454593173118241) (4294835170694817790909729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082F01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G011082F01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G011082F01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G011082F01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4294835170694817790909729 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (16033851454593173118241 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4294835170694817790909729 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G011082F01LogY ^ 2) * q11EdgeS005G011082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G011082F01LogY ^ 2) * q11EdgeS005G011082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G011082F01LogY ^ 2) * q11EdgeS005G011082F01LogH6)) = q11EdgeS005G011082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G011082F01LogY ^ 2) 5 0 q11EdgeS005G011082F01LogH6 q11EdgeS005G011082F01LogH5 q11EdgeS005G011082F01LogH6_exact hBridge32
theorem q11EdgeS005G011082F01LogH4_exact : hsum (q11EdgeS005G011082F01LogY ^ 2) 4 2 = q11EdgeS005G011082F01LogH4 := by
  have hBridge1 : q11EdgeS005G011082F01LogY = N3.frac (-126624845329) (2072398410223) := by simp only [q11EdgeS005G011082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2072398410223 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2072398410223 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4294835170694817790909729 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-126624845329 : Int) * (-126624845329 : Int) * (4294835170694817790909729 : Int) = (16033851454593173118241 : Int) * 2072398410223 * 2072398410223 := by decide +kernel
  have hBridge6 : (q11EdgeS005G011082F01LogY * q11EdgeS005G011082F01LogY) = N3.frac (16033851454593173118241) (4294835170694817790909729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082F01LogY ^ 2) = (q11EdgeS005G011082F01LogY * q11EdgeS005G011082F01LogY) := pow_two q11EdgeS005G011082F01LogY
  have hBridge8 : (q11EdgeS005G011082F01LogY ^ 2) = N3.frac (16033851454593173118241) (4294835170694817790909729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082F01LogH4 = N3.frac (47387491540734334258071188) (425188681898786961300063171) := by simp only [q11EdgeS005G011082F01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G011082F01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G011082F01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4294835170694817790909729 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (47243186877642995700007019 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (16033851454593173118241 : Int) * (1 : Int) * (47243186877642995700007019 : Int) = (16033851454593173118241 : Int) * 4294835170694817790909729 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G011082F01LogY ^ 2) * q11EdgeS005G011082F01LogH5) = N3.frac (16033851454593173118241) (47243186877642995700007019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (47243186877642995700007019 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (425188681898786961300063171 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 47243186877642995700007019 + (16033851454593173118241 : Int) * 9) * (425188681898786961300063171 : Int) = (47387491540734334258071188 : Int) * 9 * 47243186877642995700007019 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G011082F01LogY ^ 2) * q11EdgeS005G011082F01LogH5)) = N3.frac (47387491540734334258071188) (425188681898786961300063171) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (425188681898786961300063171 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (425188681898786961300063171 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (47387491540734334258071188 : Int) * 425188681898786961300063171 = (47387491540734334258071188 : Int) * 425188681898786961300063171 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G011082F01LogY ^ 2) * q11EdgeS005G011082F01LogH5)) = q11EdgeS005G011082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G011082F01LogY ^ 2) 4 1 q11EdgeS005G011082F01LogH5 q11EdgeS005G011082F01LogH4 q11EdgeS005G011082F01LogH5_exact hBridge32
theorem q11EdgeS005G011082F01LogH3_exact : hsum (q11EdgeS005G011082F01LogY ^ 2) 3 3 = q11EdgeS005G011082F01LogH3 := by
  have hBridge1 : q11EdgeS005G011082F01LogY = N3.frac (-126624845329) (2072398410223) := by simp only [q11EdgeS005G011082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2072398410223 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2072398410223 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4294835170694817790909729 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-126624845329 : Int) * (-126624845329 : Int) * (4294835170694817790909729 : Int) = (16033851454593173118241 : Int) * 2072398410223 * 2072398410223 := by decide +kernel
  have hBridge6 : (q11EdgeS005G011082F01LogY * q11EdgeS005G011082F01LogY) = N3.frac (16033851454593173118241) (4294835170694817790909729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082F01LogY ^ 2) = (q11EdgeS005G011082F01LogY * q11EdgeS005G011082F01LogY) := pow_two q11EdgeS005G011082F01LogY
  have hBridge8 : (q11EdgeS005G011082F01LogY ^ 2) = N3.frac (16033851454593173118241) (4294835170694817790909729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082F01LogH3 = N3.frac (1831433933201470756647535196423256023259814093872815) (12782807136401968976839724051912657369958100809434613) := by simp only [q11EdgeS005G011082F01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G011082F01LogH4 = N3.frac (47387491540734334258071188) (425188681898786961300063171) := by simp only [q11EdgeS005G011082F01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4294835170694817790909729 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (425188681898786961300063171 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1826115305200281282405674864558951052851157258490659 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (16033851454593173118241 : Int) * (47387491540734334258071188 : Int) * (1826115305200281282405674864558951052851157258490659 : Int) = (759804000169924891694333123472138629808119340308 : Int) * 4294835170694817790909729 * 425188681898786961300063171 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G011082F01LogY ^ 2) * q11EdgeS005G011082F01LogH4) = N3.frac (759804000169924891694333123472138629808119340308) (1826115305200281282405674864558951052851157258490659) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1826115305200281282405674864558951052851157258490659 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (12782807136401968976839724051912657369958100809434613 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1826115305200281282405674864558951052851157258490659 + (759804000169924891694333123472138629808119340308 : Int) * 7) * (12782807136401968976839724051912657369958100809434613 : Int) = (1831433933201470756647535196423256023259814093872815 : Int) * 7 * 1826115305200281282405674864558951052851157258490659 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G011082F01LogY ^ 2) * q11EdgeS005G011082F01LogH4)) = N3.frac (1831433933201470756647535196423256023259814093872815) (12782807136401968976839724051912657369958100809434613) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12782807136401968976839724051912657369958100809434613 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (12782807136401968976839724051912657369958100809434613 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1831433933201470756647535196423256023259814093872815 : Int) * 12782807136401968976839724051912657369958100809434613 = (1831433933201470756647535196423256023259814093872815 : Int) * 12782807136401968976839724051912657369958100809434613 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G011082F01LogY ^ 2) * q11EdgeS005G011082F01LogH4)) = q11EdgeS005G011082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G011082F01LogY ^ 2) 3 2 q11EdgeS005G011082F01LogH4 q11EdgeS005G011082F01LogH3 q11EdgeS005G011082F01LogH4_exact hBridge32
theorem q11EdgeS005G011082F01LogH2_exact : hsum (q11EdgeS005G011082F01LogY ^ 2) 2 4 = q11EdgeS005G011082F01LogH2 := by
  have hBridge1 : q11EdgeS005G011082F01LogY = N3.frac (-126624845329) (2072398410223) := by simp only [q11EdgeS005G011082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2072398410223 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2072398410223 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4294835170694817790909729 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-126624845329 : Int) * (-126624845329 : Int) * (4294835170694817790909729 : Int) = (16033851454593173118241 : Int) * 2072398410223 * 2072398410223 := by decide +kernel
  have hBridge6 : (q11EdgeS005G011082F01LogY * q11EdgeS005G011082F01LogY) = N3.frac (16033851454593173118241) (4294835170694817790909729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082F01LogY ^ 2) = (q11EdgeS005G011082F01LogY * q11EdgeS005G011082F01LogY) := pow_two q11EdgeS005G011082F01LogY
  have hBridge8 : (q11EdgeS005G011082F01LogY ^ 2) = N3.frac (16033851454593173118241) (4294835170694817790909729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082F01LogH2 = N3.frac (55046874367797153925837202591195027682545915017780091783415349583259463641952) (274500248348139427175600486503887758629734879858045968006311960227157055249385) := by simp only [q11EdgeS005G011082F01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G011082F01LogH3 = N3.frac (1831433933201470756647535196423256023259814093872815) (12782807136401968976839724051912657369958100809434613) := by simp only [q11EdgeS005G011082F01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4294835170694817790909729 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (12782807136401968976839724051912657369958100809434613 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (54900049669627885435120097300777551725946975971609193601262392045431411049877 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (16033851454593173118241 : Int) * (1831433933201470756647535196423256023259814093872815 : Int) * (54900049669627885435120097300777551725946975971609193601262392045431411049877 : Int) = (29364939633853698143421058083495191319787809234179636430591507565610518415 : Int) * 4294835170694817790909729 * 12782807136401968976839724051912657369958100809434613 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G011082F01LogY ^ 2) * q11EdgeS005G011082F01LogH3) = N3.frac (29364939633853698143421058083495191319787809234179636430591507565610518415) (54900049669627885435120097300777551725946975971609193601262392045431411049877) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (54900049669627885435120097300777551725946975971609193601262392045431411049877 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (274500248348139427175600486503887758629734879858045968006311960227157055249385 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 54900049669627885435120097300777551725946975971609193601262392045431411049877 + (29364939633853698143421058083495191319787809234179636430591507565610518415 : Int) * 5) * (274500248348139427175600486503887758629734879858045968006311960227157055249385 : Int) = (55046874367797153925837202591195027682545915017780091783415349583259463641952 : Int) * 5 * 54900049669627885435120097300777551725946975971609193601262392045431411049877 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G011082F01LogY ^ 2) * q11EdgeS005G011082F01LogH3)) = N3.frac (55046874367797153925837202591195027682545915017780091783415349583259463641952) (274500248348139427175600486503887758629734879858045968006311960227157055249385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (274500248348139427175600486503887758629734879858045968006311960227157055249385 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (274500248348139427175600486503887758629734879858045968006311960227157055249385 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (55046874367797153925837202591195027682545915017780091783415349583259463641952 : Int) * 274500248348139427175600486503887758629734879858045968006311960227157055249385 = (55046874367797153925837202591195027682545915017780091783415349583259463641952 : Int) * 274500248348139427175600486503887758629734879858045968006311960227157055249385 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G011082F01LogY ^ 2) * q11EdgeS005G011082F01LogH3)) = q11EdgeS005G011082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G011082F01LogY ^ 2) 2 3 q11EdgeS005G011082F01LogH3 q11EdgeS005G011082F01LogH2 q11EdgeS005G011082F01LogH3_exact hBridge32
theorem q11EdgeS005G011082F01LogH1_exact : hsum (q11EdgeS005G011082F01LogY ^ 2) 1 5 = q11EdgeS005G011082F01LogH1 := by
  have hBridge1 : q11EdgeS005G011082F01LogY = N3.frac (-126624845329) (2072398410223) := by simp only [q11EdgeS005G011082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2072398410223 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2072398410223 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4294835170694817790909729 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-126624845329 : Int) * (-126624845329 : Int) * (4294835170694817790909729 : Int) = (16033851454593173118241 : Int) * 2072398410223 * 2072398410223 := by decide +kernel
  have hBridge6 : (q11EdgeS005G011082F01LogY * q11EdgeS005G011082F01LogY) = N3.frac (16033851454593173118241) (4294835170694817790909729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082F01LogY ^ 2) = (q11EdgeS005G011082F01LogY * q11EdgeS005G011082F01LogY) := pow_two q11EdgeS005G011082F01LogY
  have hBridge8 : (q11EdgeS005G011082F01LogY ^ 2) = N3.frac (16033851454593173118241) (4294835170694817790909729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082F01LogH1 = N3.frac (393860387063336669406318666498085376335871017214977808886606682364726240271798322408908259592223301987) (1178933320970051272058848959137528692396044343635921555149556484502171992682707155247226945274117766665) := by simp only [q11EdgeS005G011082F01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G011082F01LogH2 = N3.frac (55046874367797153925837202591195027682545915017780091783415349583259463641952) (274500248348139427175600486503887758629734879858045968006311960227157055249385) := by simp only [q11EdgeS005G011082F01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4294835170694817790909729 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (274500248348139427175600486503887758629734879858045968006311960227157055249385 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1178933320970051272058848959137528692396044343635921555149556484502171992682707155247226945274117766665 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (16033851454593173118241 : Int) * (55046874367797153925837202591195027682545915017780091783415349583259463641952 : Int) * (1178933320970051272058848959137528692396044343635921555149556484502171992682707155247226945274117766665 : Int) = (882613406652912053369013452242478870522902669670623836754520864002242710895937326499277834184046432 : Int) * 4294835170694817790909729 * 274500248348139427175600486503887758629734879858045968006311960227157055249385 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G011082F01LogY ^ 2) * q11EdgeS005G011082F01LogH2) = N3.frac (882613406652912053369013452242478870522902669670623836754520864002242710895937326499277834184046432) (1178933320970051272058848959137528692396044343635921555149556484502171992682707155247226945274117766665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1178933320970051272058848959137528692396044343635921555149556484502171992682707155247226945274117766665 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1178933320970051272058848959137528692396044343635921555149556484502171992682707155247226945274117766665 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1178933320970051272058848959137528692396044343635921555149556484502171992682707155247226945274117766665 + (882613406652912053369013452242478870522902669670623836754520864002242710895937326499277834184046432 : Int) * 3) * (1178933320970051272058848959137528692396044343635921555149556484502171992682707155247226945274117766665 : Int) = (393860387063336669406318666498085376335871017214977808886606682364726240271798322408908259592223301987 : Int) * 3 * 1178933320970051272058848959137528692396044343635921555149556484502171992682707155247226945274117766665 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G011082F01LogY ^ 2) * q11EdgeS005G011082F01LogH2)) = N3.frac (393860387063336669406318666498085376335871017214977808886606682364726240271798322408908259592223301987) (1178933320970051272058848959137528692396044343635921555149556484502171992682707155247226945274117766665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1178933320970051272058848959137528692396044343635921555149556484502171992682707155247226945274117766665 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1178933320970051272058848959137528692396044343635921555149556484502171992682707155247226945274117766665 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (393860387063336669406318666498085376335871017214977808886606682364726240271798322408908259592223301987 : Int) * 1178933320970051272058848959137528692396044343635921555149556484502171992682707155247226945274117766665 = (393860387063336669406318666498085376335871017214977808886606682364726240271798322408908259592223301987 : Int) * 1178933320970051272058848959137528692396044343635921555149556484502171992682707155247226945274117766665 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G011082F01LogY ^ 2) * q11EdgeS005G011082F01LogH2)) = q11EdgeS005G011082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G011082F01LogY ^ 2) 1 4 q11EdgeS005G011082F01LogH2 q11EdgeS005G011082F01LogH1 q11EdgeS005G011082F01LogH2_exact hBridge32
theorem q11EdgeS005G011082F01LogH0_exact : hsum (q11EdgeS005G011082F01LogY ^ 2) 0 6 = q11EdgeS005G011082F01LogH0 := by
  have hBridge1 : q11EdgeS005G011082F01LogY = N3.frac (-126624845329) (2072398410223) := by simp only [q11EdgeS005G011082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2072398410223 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2072398410223 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4294835170694817790909729 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-126624845329 : Int) * (-126624845329 : Int) * (4294835170694817790909729 : Int) = (16033851454593173118241 : Int) * 2072398410223 * 2072398410223 := by decide +kernel
  have hBridge6 : (q11EdgeS005G011082F01LogY * q11EdgeS005G011082F01LogY) = N3.frac (16033851454593173118241) (4294835170694817790909729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082F01LogY ^ 2) = (q11EdgeS005G011082F01LogY * q11EdgeS005G011082F01LogY) := pow_two q11EdgeS005G011082F01LogY
  have hBridge8 : (q11EdgeS005G011082F01LogY ^ 2) = N3.frac (16033851454593173118241) (4294835170694817790909729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082F01LogH0 = N3.frac (5069639389746240676488662318109708465086419649730621967383100841448936120281346125786370684375149246191089341015440462301628652) (5063324290806218565647864331613133052397205412786555745809282403795429452049292606411811511092257902374413580581188852100383785) := by simp only [q11EdgeS005G011082F01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G011082F01LogH1 = N3.frac (393860387063336669406318666498085376335871017214977808886606682364726240271798322408908259592223301987) (1178933320970051272058848959137528692396044343635921555149556484502171992682707155247226945274117766665) := by simp only [q11EdgeS005G011082F01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4294835170694817790909729 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1178933320970051272058848959137528692396044343635921555149556484502171992682707155247226945274117766665 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (5063324290806218565647864331613133052397205412786555745809282403795429452049292606411811511092257902374413580581188852100383785 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (16033851454593173118241 : Int) * (393860387063336669406318666498085376335871017214977808886606682364726240271798322408908259592223301987 : Int) * (5063324290806218565647864331613133052397205412786555745809282403795429452049292606411811511092257902374413580581188852100383785 : Int) = (6315098940022110840797986496575412689214236944066221573818437653506668232053519374559173282891343816675760434251610201244867 : Int) * 4294835170694817790909729 * 1178933320970051272058848959137528692396044343635921555149556484502171992682707155247226945274117766665 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G011082F01LogY ^ 2) * q11EdgeS005G011082F01LogH1) = N3.frac (6315098940022110840797986496575412689214236944066221573818437653506668232053519374559173282891343816675760434251610201244867) (5063324290806218565647864331613133052397205412786555745809282403795429452049292606411811511092257902374413580581188852100383785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (5063324290806218565647864331613133052397205412786555745809282403795429452049292606411811511092257902374413580581188852100383785 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (5063324290806218565647864331613133052397205412786555745809282403795429452049292606411811511092257902374413580581188852100383785 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 5063324290806218565647864331613133052397205412786555745809282403795429452049292606411811511092257902374413580581188852100383785 + (6315098940022110840797986496575412689214236944066221573818437653506668232053519374559173282891343816675760434251610201244867 : Int) * 1) * (5063324290806218565647864331613133052397205412786555745809282403795429452049292606411811511092257902374413580581188852100383785 : Int) = (5069639389746240676488662318109708465086419649730621967383100841448936120281346125786370684375149246191089341015440462301628652 : Int) * 1 * 5063324290806218565647864331613133052397205412786555745809282403795429452049292606411811511092257902374413580581188852100383785 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G011082F01LogY ^ 2) * q11EdgeS005G011082F01LogH1)) = N3.frac (5069639389746240676488662318109708465086419649730621967383100841448936120281346125786370684375149246191089341015440462301628652) (5063324290806218565647864331613133052397205412786555745809282403795429452049292606411811511092257902374413580581188852100383785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5063324290806218565647864331613133052397205412786555745809282403795429452049292606411811511092257902374413580581188852100383785 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (5063324290806218565647864331613133052397205412786555745809282403795429452049292606411811511092257902374413580581188852100383785 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (5069639389746240676488662318109708465086419649730621967383100841448936120281346125786370684375149246191089341015440462301628652 : Int) * 5063324290806218565647864331613133052397205412786555745809282403795429452049292606411811511092257902374413580581188852100383785 = (5069639389746240676488662318109708465086419649730621967383100841448936120281346125786370684375149246191089341015440462301628652 : Int) * 5063324290806218565647864331613133052397205412786555745809282403795429452049292606411811511092257902374413580581188852100383785 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G011082F01LogY ^ 2) * q11EdgeS005G011082F01LogH1)) = q11EdgeS005G011082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G011082F01LogY ^ 2) 0 5 q11EdgeS005G011082F01LogH1 q11EdgeS005G011082F01LogH0 q11EdgeS005G011082F01LogH1_exact hBridge32
theorem q11EdgeS005G011082F01LogP0_exact : (q11EdgeS005G011082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G011082F01LogP0 := by
  have hBridge1 : q11EdgeS005G011082F01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G011082F01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G011082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G011082F01LogP1_exact : (q11EdgeS005G011082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G011082F01LogP1 := by
  have hBridge1 : q11EdgeS005G011082F01LogP1 = N3.frac (16033851454593173118241) (4294835170694817790909729) := by simp only [q11EdgeS005G011082F01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G011082F01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G011082F01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G011082F01LogY = N3.frac (-126624845329) (2072398410223) := by simp only [q11EdgeS005G011082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2072398410223 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2072398410223 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4294835170694817790909729 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-126624845329 : Int) * (-126624845329 : Int) * (4294835170694817790909729 : Int) = (16033851454593173118241 : Int) * 2072398410223 * 2072398410223 := by decide +kernel
  have hBridge8 : (q11EdgeS005G011082F01LogY * q11EdgeS005G011082F01LogY) = N3.frac (16033851454593173118241) (4294835170694817790909729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082F01LogY ^ 2) = (q11EdgeS005G011082F01LogY * q11EdgeS005G011082F01LogY) := pow_two q11EdgeS005G011082F01LogY
  have hBridge10 : (q11EdgeS005G011082F01LogY ^ 2) = N3.frac (16033851454593173118241) (4294835170694817790909729) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4294835170694817790909729 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4294835170694817790909729 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (16033851454593173118241 : Int) * (4294835170694817790909729 : Int) = (16033851454593173118241 : Int) * 1 * 4294835170694817790909729 := by decide +kernel
  have hBridge15 : (q11EdgeS005G011082F01LogP0 * (q11EdgeS005G011082F01LogY ^ 2)) = N3.frac (16033851454593173118241) (4294835170694817790909729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4294835170694817790909729 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4294835170694817790909729 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (16033851454593173118241 : Int) * 4294835170694817790909729 = (16033851454593173118241 : Int) * 4294835170694817790909729 := by decide +kernel
  have hBridge19 : (q11EdgeS005G011082F01LogP0 * (q11EdgeS005G011082F01LogY ^ 2)) = q11EdgeS005G011082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082F01LogY ^ 2) 0 q11EdgeS005G011082F01LogP0 q11EdgeS005G011082F01LogP1 q11EdgeS005G011082F01LogP0_exact hBridge19
theorem q11EdgeS005G011082F01LogP2_exact : (q11EdgeS005G011082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G011082F01LogP2 := by
  have hBridge1 : q11EdgeS005G011082F01LogP2 = N3.frac (257084392467959613445116197893031751366934081) (18445609143437184670764392571302535887385426853441) := by simp only [q11EdgeS005G011082F01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G011082F01LogP1 = N3.frac (16033851454593173118241) (4294835170694817790909729) := by simp only [q11EdgeS005G011082F01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G011082F01LogY = N3.frac (-126624845329) (2072398410223) := by simp only [q11EdgeS005G011082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2072398410223 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2072398410223 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4294835170694817790909729 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-126624845329 : Int) * (-126624845329 : Int) * (4294835170694817790909729 : Int) = (16033851454593173118241 : Int) * 2072398410223 * 2072398410223 := by decide +kernel
  have hBridge8 : (q11EdgeS005G011082F01LogY * q11EdgeS005G011082F01LogY) = N3.frac (16033851454593173118241) (4294835170694817790909729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082F01LogY ^ 2) = (q11EdgeS005G011082F01LogY * q11EdgeS005G011082F01LogY) := pow_two q11EdgeS005G011082F01LogY
  have hBridge10 : (q11EdgeS005G011082F01LogY ^ 2) = N3.frac (16033851454593173118241) (4294835170694817790909729) := hBridge9.trans hBridge8
  have hInt11 : (4294835170694817790909729 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4294835170694817790909729 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (18445609143437184670764392571302535887385426853441 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (16033851454593173118241 : Int) * (16033851454593173118241 : Int) * (18445609143437184670764392571302535887385426853441 : Int) = (257084392467959613445116197893031751366934081 : Int) * 4294835170694817790909729 * 4294835170694817790909729 := by decide +kernel
  have hBridge15 : (q11EdgeS005G011082F01LogP1 * (q11EdgeS005G011082F01LogY ^ 2)) = N3.frac (257084392467959613445116197893031751366934081) (18445609143437184670764392571302535887385426853441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (18445609143437184670764392571302535887385426853441 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (18445609143437184670764392571302535887385426853441 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (257084392467959613445116197893031751366934081 : Int) * 18445609143437184670764392571302535887385426853441 = (257084392467959613445116197893031751366934081 : Int) * 18445609143437184670764392571302535887385426853441 := by decide +kernel
  have hBridge19 : (q11EdgeS005G011082F01LogP1 * (q11EdgeS005G011082F01LogY ^ 2)) = q11EdgeS005G011082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082F01LogY ^ 2) 1 q11EdgeS005G011082F01LogP1 q11EdgeS005G011082F01LogP2 q11EdgeS005G011082F01LogP1_exact hBridge19
theorem q11EdgeS005G011082F01LogP3_exact : (q11EdgeS005G011082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G011082F01LogP3 := by
  have hBridge1 : q11EdgeS005G011082F01LogP3 = N3.frac (4122052960125596447181566956376231446939670180287549477006665671521) (79220850894123932806811107216129223269764756091788158154779786501344027489) := by simp only [q11EdgeS005G011082F01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G011082F01LogP2 = N3.frac (257084392467959613445116197893031751366934081) (18445609143437184670764392571302535887385426853441) := by simp only [q11EdgeS005G011082F01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G011082F01LogY = N3.frac (-126624845329) (2072398410223) := by simp only [q11EdgeS005G011082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2072398410223 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2072398410223 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4294835170694817790909729 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-126624845329 : Int) * (-126624845329 : Int) * (4294835170694817790909729 : Int) = (16033851454593173118241 : Int) * 2072398410223 * 2072398410223 := by decide +kernel
  have hBridge8 : (q11EdgeS005G011082F01LogY * q11EdgeS005G011082F01LogY) = N3.frac (16033851454593173118241) (4294835170694817790909729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082F01LogY ^ 2) = (q11EdgeS005G011082F01LogY * q11EdgeS005G011082F01LogY) := pow_two q11EdgeS005G011082F01LogY
  have hBridge10 : (q11EdgeS005G011082F01LogY ^ 2) = N3.frac (16033851454593173118241) (4294835170694817790909729) := hBridge9.trans hBridge8
  have hInt11 : (18445609143437184670764392571302535887385426853441 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4294835170694817790909729 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (79220850894123932806811107216129223269764756091788158154779786501344027489 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (257084392467959613445116197893031751366934081 : Int) * (16033851454593173118241 : Int) * (79220850894123932806811107216129223269764756091788158154779786501344027489 : Int) = (4122052960125596447181566956376231446939670180287549477006665671521 : Int) * 18445609143437184670764392571302535887385426853441 * 4294835170694817790909729 := by decide +kernel
  have hBridge15 : (q11EdgeS005G011082F01LogP2 * (q11EdgeS005G011082F01LogY ^ 2)) = N3.frac (4122052960125596447181566956376231446939670180287549477006665671521) (79220850894123932806811107216129223269764756091788158154779786501344027489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (79220850894123932806811107216129223269764756091788158154779786501344027489 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (79220850894123932806811107216129223269764756091788158154779786501344027489 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4122052960125596447181566956376231446939670180287549477006665671521 : Int) * 79220850894123932806811107216129223269764756091788158154779786501344027489 = (4122052960125596447181566956376231446939670180287549477006665671521 : Int) * 79220850894123932806811107216129223269764756091788158154779786501344027489 := by decide +kernel
  have hBridge19 : (q11EdgeS005G011082F01LogP2 * (q11EdgeS005G011082F01LogY ^ 2)) = q11EdgeS005G011082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082F01LogY ^ 2) 2 q11EdgeS005G011082F01LogP2 q11EdgeS005G011082F01LogP3 q11EdgeS005G011082F01LogP2_exact hBridge19
theorem q11EdgeS005G011082F01LogP4_exact : (q11EdgeS005G011082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G011082F01LogP4 := by
  have hBridge1 : q11EdgeS005G011082F01LogP4 = N3.frac (66092384850619889625171646025066074283964371395441494817445514318313484848652281799314561) (340240496672453469569653379260470041095539493112820073636235637662964500052729337733687430093540481) := by simp only [q11EdgeS005G011082F01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G011082F01LogP3 = N3.frac (4122052960125596447181566956376231446939670180287549477006665671521) (79220850894123932806811107216129223269764756091788158154779786501344027489) := by simp only [q11EdgeS005G011082F01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G011082F01LogY = N3.frac (-126624845329) (2072398410223) := by simp only [q11EdgeS005G011082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2072398410223 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2072398410223 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4294835170694817790909729 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-126624845329 : Int) * (-126624845329 : Int) * (4294835170694817790909729 : Int) = (16033851454593173118241 : Int) * 2072398410223 * 2072398410223 := by decide +kernel
  have hBridge8 : (q11EdgeS005G011082F01LogY * q11EdgeS005G011082F01LogY) = N3.frac (16033851454593173118241) (4294835170694817790909729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082F01LogY ^ 2) = (q11EdgeS005G011082F01LogY * q11EdgeS005G011082F01LogY) := pow_two q11EdgeS005G011082F01LogY
  have hBridge10 : (q11EdgeS005G011082F01LogY ^ 2) = N3.frac (16033851454593173118241) (4294835170694817790909729) := hBridge9.trans hBridge8
  have hInt11 : (79220850894123932806811107216129223269764756091788158154779786501344027489 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4294835170694817790909729 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (340240496672453469569653379260470041095539493112820073636235637662964500052729337733687430093540481 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4122052960125596447181566956376231446939670180287549477006665671521 : Int) * (16033851454593173118241 : Int) * (340240496672453469569653379260470041095539493112820073636235637662964500052729337733687430093540481 : Int) = (66092384850619889625171646025066074283964371395441494817445514318313484848652281799314561 : Int) * 79220850894123932806811107216129223269764756091788158154779786501344027489 * 4294835170694817790909729 := by decide +kernel
  have hBridge15 : (q11EdgeS005G011082F01LogP3 * (q11EdgeS005G011082F01LogY ^ 2)) = N3.frac (66092384850619889625171646025066074283964371395441494817445514318313484848652281799314561) (340240496672453469569653379260470041095539493112820073636235637662964500052729337733687430093540481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (340240496672453469569653379260470041095539493112820073636235637662964500052729337733687430093540481 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (340240496672453469569653379260470041095539493112820073636235637662964500052729337733687430093540481 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (66092384850619889625171646025066074283964371395441494817445514318313484848652281799314561 : Int) * 340240496672453469569653379260470041095539493112820073636235637662964500052729337733687430093540481 = (66092384850619889625171646025066074283964371395441494817445514318313484848652281799314561 : Int) * 340240496672453469569653379260470041095539493112820073636235637662964500052729337733687430093540481 := by decide +kernel
  have hBridge19 : (q11EdgeS005G011082F01LogP3 * (q11EdgeS005G011082F01LogY ^ 2)) = q11EdgeS005G011082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082F01LogY ^ 2) 3 q11EdgeS005G011082F01LogP3 q11EdgeS005G011082F01LogP4 q11EdgeS005G011082F01LogP3_exact hBridge19
theorem q11EdgeS005G011082F01LogP5_exact : (q11EdgeS005G011082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G011082F01LogP5 := by
  have hBridge1 : q11EdgeS005G011082F01LogP5 = N3.frac (1059715480974643516081704340529357305561561261314075308134611680292214884642682381728191892034460962324806007201) (1461276851603526281572255218358768557690391172521372509613068514803875743737169583380032182133407764033019792375523478239649) := by simp only [q11EdgeS005G011082F01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G011082F01LogP4 = N3.frac (66092384850619889625171646025066074283964371395441494817445514318313484848652281799314561) (340240496672453469569653379260470041095539493112820073636235637662964500052729337733687430093540481) := by simp only [q11EdgeS005G011082F01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G011082F01LogY = N3.frac (-126624845329) (2072398410223) := by simp only [q11EdgeS005G011082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2072398410223 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2072398410223 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4294835170694817790909729 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-126624845329 : Int) * (-126624845329 : Int) * (4294835170694817790909729 : Int) = (16033851454593173118241 : Int) * 2072398410223 * 2072398410223 := by decide +kernel
  have hBridge8 : (q11EdgeS005G011082F01LogY * q11EdgeS005G011082F01LogY) = N3.frac (16033851454593173118241) (4294835170694817790909729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082F01LogY ^ 2) = (q11EdgeS005G011082F01LogY * q11EdgeS005G011082F01LogY) := pow_two q11EdgeS005G011082F01LogY
  have hBridge10 : (q11EdgeS005G011082F01LogY ^ 2) = N3.frac (16033851454593173118241) (4294835170694817790909729) := hBridge9.trans hBridge8
  have hInt11 : (340240496672453469569653379260470041095539493112820073636235637662964500052729337733687430093540481 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4294835170694817790909729 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1461276851603526281572255218358768557690391172521372509613068514803875743737169583380032182133407764033019792375523478239649 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (66092384850619889625171646025066074283964371395441494817445514318313484848652281799314561 : Int) * (16033851454593173118241 : Int) * (1461276851603526281572255218358768557690391172521372509613068514803875743737169583380032182133407764033019792375523478239649 : Int) = (1059715480974643516081704340529357305561561261314075308134611680292214884642682381728191892034460962324806007201 : Int) * 340240496672453469569653379260470041095539493112820073636235637662964500052729337733687430093540481 * 4294835170694817790909729 := by decide +kernel
  have hBridge15 : (q11EdgeS005G011082F01LogP4 * (q11EdgeS005G011082F01LogY ^ 2)) = N3.frac (1059715480974643516081704340529357305561561261314075308134611680292214884642682381728191892034460962324806007201) (1461276851603526281572255218358768557690391172521372509613068514803875743737169583380032182133407764033019792375523478239649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1461276851603526281572255218358768557690391172521372509613068514803875743737169583380032182133407764033019792375523478239649 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1461276851603526281572255218358768557690391172521372509613068514803875743737169583380032182133407764033019792375523478239649 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1059715480974643516081704340529357305561561261314075308134611680292214884642682381728191892034460962324806007201 : Int) * 1461276851603526281572255218358768557690391172521372509613068514803875743737169583380032182133407764033019792375523478239649 = (1059715480974643516081704340529357305561561261314075308134611680292214884642682381728191892034460962324806007201 : Int) * 1461276851603526281572255218358768557690391172521372509613068514803875743737169583380032182133407764033019792375523478239649 := by decide +kernel
  have hBridge19 : (q11EdgeS005G011082F01LogP4 * (q11EdgeS005G011082F01LogY ^ 2)) = q11EdgeS005G011082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082F01LogY ^ 2) 4 q11EdgeS005G011082F01LogP4 q11EdgeS005G011082F01LogP5 q11EdgeS005G011082F01LogP4_exact hBridge19
theorem q11EdgeS005G011082F01LogP6_exact : (q11EdgeS005G011082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G011082F01LogP6 := by
  have hBridge1 : q11EdgeS005G011082F01LogP6 = N3.frac (16991320606080192013756297927482303557265384705774365474961660609568423296387108845932686612340017185974724837279479120210825870453441) (6275943216389016724054530624124645336203319142720557490903300394882152908884701597556891278812011535757619610394803292434989349596908606891187645121) := by simp only [q11EdgeS005G011082F01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G011082F01LogP5 = N3.frac (1059715480974643516081704340529357305561561261314075308134611680292214884642682381728191892034460962324806007201) (1461276851603526281572255218358768557690391172521372509613068514803875743737169583380032182133407764033019792375523478239649) := by simp only [q11EdgeS005G011082F01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G011082F01LogY = N3.frac (-126624845329) (2072398410223) := by simp only [q11EdgeS005G011082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2072398410223 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2072398410223 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4294835170694817790909729 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-126624845329 : Int) * (-126624845329 : Int) * (4294835170694817790909729 : Int) = (16033851454593173118241 : Int) * 2072398410223 * 2072398410223 := by decide +kernel
  have hBridge8 : (q11EdgeS005G011082F01LogY * q11EdgeS005G011082F01LogY) = N3.frac (16033851454593173118241) (4294835170694817790909729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082F01LogY ^ 2) = (q11EdgeS005G011082F01LogY * q11EdgeS005G011082F01LogY) := pow_two q11EdgeS005G011082F01LogY
  have hBridge10 : (q11EdgeS005G011082F01LogY ^ 2) = N3.frac (16033851454593173118241) (4294835170694817790909729) := hBridge9.trans hBridge8
  have hInt11 : (1461276851603526281572255218358768557690391172521372509613068514803875743737169583380032182133407764033019792375523478239649 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4294835170694817790909729 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (6275943216389016724054530624124645336203319142720557490903300394882152908884701597556891278812011535757619610394803292434989349596908606891187645121 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1059715480974643516081704340529357305561561261314075308134611680292214884642682381728191892034460962324806007201 : Int) * (16033851454593173118241 : Int) * (6275943216389016724054530624124645336203319142720557490903300394882152908884701597556891278812011535757619610394803292434989349596908606891187645121 : Int) = (16991320606080192013756297927482303557265384705774365474961660609568423296387108845932686612340017185974724837279479120210825870453441 : Int) * 1461276851603526281572255218358768557690391172521372509613068514803875743737169583380032182133407764033019792375523478239649 * 4294835170694817790909729 := by decide +kernel
  have hBridge15 : (q11EdgeS005G011082F01LogP5 * (q11EdgeS005G011082F01LogY ^ 2)) = N3.frac (16991320606080192013756297927482303557265384705774365474961660609568423296387108845932686612340017185974724837279479120210825870453441) (6275943216389016724054530624124645336203319142720557490903300394882152908884701597556891278812011535757619610394803292434989349596908606891187645121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6275943216389016724054530624124645336203319142720557490903300394882152908884701597556891278812011535757619610394803292434989349596908606891187645121 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (6275943216389016724054530624124645336203319142720557490903300394882152908884701597556891278812011535757619610394803292434989349596908606891187645121 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (16991320606080192013756297927482303557265384705774365474961660609568423296387108845932686612340017185974724837279479120210825870453441 : Int) * 6275943216389016724054530624124645336203319142720557490903300394882152908884701597556891278812011535757619610394803292434989349596908606891187645121 = (16991320606080192013756297927482303557265384705774365474961660609568423296387108845932686612340017185974724837279479120210825870453441 : Int) * 6275943216389016724054530624124645336203319142720557490903300394882152908884701597556891278812011535757619610394803292434989349596908606891187645121 := by decide +kernel
  have hBridge19 : (q11EdgeS005G011082F01LogP5 * (q11EdgeS005G011082F01LogY ^ 2)) = q11EdgeS005G011082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082F01LogY ^ 2) 5 q11EdgeS005G011082F01LogP5 q11EdgeS005G011082F01LogP6 q11EdgeS005G011082F01LogP5_exact hBridge19
def q11EdgeS005G011082F01LogPositive : QI := ⟨((2151840872273 : Rat) / 1099511627776), ((2151840872275 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G011082F01LogPositive_exact : logPos q11EdgeS005G011082F01LogArgument q11EdgeS005G011082F01LogK = q11EdgeS005G011082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G011082F01LogArgument q11EdgeS005G011082F01LogK q11EdgeS005G011082F01LogDown q11EdgeS005G011082F01LogUp q11EdgeS005G011082F01LogY q11EdgeS005G011082F01LogH0 q11EdgeS005G011082F01LogP6 q11EdgeS005G011082F01LogPositive
    q11EdgeS005G011082F01LogDown_exact q11EdgeS005G011082F01LogUp_exact q11EdgeS005G011082F01LogY_exact q11EdgeS005G011082F01LogH0_exact q11EdgeS005G011082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G011082F01LogDown = N3.frac (972886782447) (1099511627776) := by simp only [q11EdgeS005G011082F01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G011082F01LogUp = N3.frac (60805423903) (68719476736) := by simp only [q11EdgeS005G011082F01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G011082F01LogY = N3.frac (-126624845329) (2072398410223) := by simp only [q11EdgeS005G011082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G011082F01LogH0 = N3.frac (5069639389746240676488662318109708465086419649730621967383100841448936120281346125786370684375149246191089341015440462301628652) (5063324290806218565647864331613133052397205412786555745809282403795429452049292606411811511092257902374413580581188852100383785) := by simp only [q11EdgeS005G011082F01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G011082F01LogP6 = N3.frac (16991320606080192013756297927482303557265384705774365474961660609568423296387108845932686612340017185974724837279479120210825870453441) (6275943216389016724054530624124645336203319142720557490903300394882152908884701597556891278812011535757619610394803292434989349596908606891187645121) := by simp only [q11EdgeS005G011082F01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (972886782447 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G011082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2072398410223 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-126624845329 : Int) * 1 < (0 : Int) * 2072398410223 := by decide +kernel
  have hBridge16 : q11EdgeS005G011082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G011082F01LogY) = N3.frac (126624845329) (2072398410223) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-126624845329) (2072398410223))
  have hInt18 : (2072398410223 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (5063324290806218565647864331613133052397205412786555745809282403795429452049292606411811511092257902374413580581188852100383785 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (10493225210710306290410901400870243418856143856586828604042922948182095937740506006959586232037126607164243441308356881472165630442167434055 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-126624845329 : Int) * (5069639389746240676488662318109708465086419649730621967383100841448936120281346125786370684375149246191089341015440462301628652 : Int) * (10493225210710306290410901400870243418856143856586828604042922948182095937740506006959586232037126607164243441308356881472165630442167434055 : Int) = (-641942303600423674219585192852752430044849884765526363134854826936881288482226793141612566405263150310237630184100684339751983404294766508 : Int) * 2072398410223 * 5063324290806218565647864331613133052397205412786555745809282403795429452049292606411811511092257902374413580581188852100383785 := by decide +kernel
  have hBridge22 : (q11EdgeS005G011082F01LogY * q11EdgeS005G011082F01LogH0) = N3.frac (-641942303600423674219585192852752430044849884765526363134854826936881288482226793141612566405263150310237630184100684339751983404294766508) (10493225210710306290410901400870243418856143856586828604042922948182095937740506006959586232037126607164243441308356881472165630442167434055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (10493225210710306290410901400870243418856143856586828604042922948182095937740506006959586232037126607164243441308356881472165630442167434055 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (10493225210710306290410901400870243418856143856586828604042922948182095937740506006959586232037126607164243441308356881472165630442167434055 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-641942303600423674219585192852752430044849884765526363134854826936881288482226793141612566405263150310237630184100684339751983404294766508 : Int) * (10493225210710306290410901400870243418856143856586828604042922948182095937740506006959586232037126607164243441308356881472165630442167434055 : Int) = (-1283884607200847348439170385705504860089699769531052726269709653873762576964453586283225132810526300620475260368201368679503966808589533016 : Int) * 1 * 10493225210710306290410901400870243418856143856586828604042922948182095937740506006959586232037126607164243441308356881472165630442167434055 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G011082F01LogY * q11EdgeS005G011082F01LogH0)) = N3.frac (-1283884607200847348439170385705504860089699769531052726269709653873762576964453586283225132810526300620475260368201368679503966808589533016) (10493225210710306290410901400870243418856143856586828604042922948182095937740506006959586232037126607164243441308356881472165630442167434055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2072398410223 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (6275943216389016724054530624124645336203319142720557490903300394882152908884701597556891278812011535757619610394803292434989349596908606891187645121 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (13006254744294419537648768748196382965741469938069986587288273522577581813808250562782649827008066150780827598440958988623078090684570162796722938097139502471983 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (126624845329 : Int) * (16991320606080192013756297927482303557265384705774365474961660609568423296387108845932686612340017185974724837279479120210825870453441 : Int) * (13006254744294419537648768748196382965741469938069986587288273522577581813808250562782649827008066150780827598440958988623078090684570162796722938097139502471983 : Int) = (2151523343680354850712512265367089946323355832574361201440137896891593457347417982125714133032983658931251360623848736742380823717518757720827089 : Int) * 2072398410223 * 6275943216389016724054530624124645336203319142720557490903300394882152908884701597556891278812011535757619610394803292434989349596908606891187645121 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G011082F01LogY) * q11EdgeS005G011082F01LogP6) = N3.frac (2151523343680354850712512265367089946323355832574361201440137896891593457347417982125714133032983658931251360623848736742380823717518757720827089) (13006254744294419537648768748196382965741469938069986587288273522577581813808250562782649827008066150780827598440958988623078090684570162796722938097139502471983) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2072398410223 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (2072398410223 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (4294835170694817790909729 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-126624845329 : Int) * (-126624845329 : Int) * (4294835170694817790909729 : Int) = (16033851454593173118241 : Int) * 2072398410223 * 2072398410223 := by decide +kernel
  have hBridge37 : (q11EdgeS005G011082F01LogY * q11EdgeS005G011082F01LogY) = N3.frac (16033851454593173118241) (4294835170694817790909729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G011082F01LogY ^ 2) = (q11EdgeS005G011082F01LogY * q11EdgeS005G011082F01LogY) := pow_two q11EdgeS005G011082F01LogY
  have hBridge39 : (q11EdgeS005G011082F01LogY ^ 2) = N3.frac (16033851454593173118241) (4294835170694817790909729) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (4294835170694817790909729 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (4294835170694817790909729 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 4294835170694817790909729 - (16033851454593173118241 : Int) * 1) * (4294835170694817790909729 : Int) = (4278801319240224617791488 : Int) * 1 * 4294835170694817790909729 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G011082F01LogY ^ 2)) = N3.frac (4278801319240224617791488) (4294835170694817790909729) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (13006254744294419537648768748196382965741469938069986587288273522577581813808250562782649827008066150780827598440958988623078090684570162796722938097139502471983 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (4294835170694817790909729 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (12957698665129016593924112966281060246835872734424514871040367347968245992938787539283642251028317731373847198532882427417057340533231378409683740706535454539776 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (4278801319240224617791488 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (2151523343680354850712512265367089946323355832574361201440137896891593457347417982125714133032983658931251360623848736742380823717518757720827089 : Int) * 4294835170694817790909729 * (12957698665129016593924112966281060246835872734424514871040367347968245992938787539283642251028317731373847198532882427417057340533231378409683740706535454539776 : Int) = (2151523343680354850712512265367089946323355832574361201440137896891593457347417982125714133032983658931251360623848736742380823717518757720827089 : Int) * 13006254744294419537648768748196382965741469938069986587288273522577581813808250562782649827008066150780827598440958988623078090684570162796722938097139502471983 * (4278801319240224617791488 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G011082F01LogY) * q11EdgeS005G011082F01LogP6) / ((1 : Rat) - (q11EdgeS005G011082F01LogY ^ 2))) = N3.frac (2151523343680354850712512265367089946323355832574361201440137896891593457347417982125714133032983658931251360623848736742380823717518757720827089) (12957698665129016593924112966281060246835872734424514871040367347968245992938787539283642251028317731373847198532882427417057340533231378409683740706535454539776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (12957698665129016593924112966281060246835872734424514871040367347968245992938787539283642251028317731373847198532882427417057340533231378409683740706535454539776 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (6478849332564508296962056483140530123417936367212257435520183673984122996469393769641821125514158865686923599266441213708528670266615689204841870353267727269888 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (2151523343680354850712512265367089946323355832574361201440137896891593457347417982125714133032983658931251360623848736742380823717518757720827089 : Int) * (6478849332564508296962056483140530123417936367212257435520183673984122996469393769641821125514158865686923599266441213708528670266615689204841870353267727269888 : Int) = (2151523343680354850712512265367089946323355832574361201440137896891593457347417982125714133032983658931251360623848736742380823717518757720827089 : Int) * 1 * 12957698665129016593924112966281060246835872734424514871040367347968245992938787539283642251028317731373847198532882427417057340533231378409683740706535454539776 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G011082F01LogY) * q11EdgeS005G011082F01LogP6) / ((1 : Rat) - (q11EdgeS005G011082F01LogY ^ 2)))) = N3.frac (2151523343680354850712512265367089946323355832574361201440137896891593457347417982125714133032983658931251360623848736742380823717518757720827089) (6478849332564508296962056483140530123417936367212257435520183673984122996469393769641821125514158865686923599266441213708528670266615689204841870353267727269888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS005G011082F01LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS005G011082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS005G011082F01LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G011082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((60805423903 : Int) * 1099511627776 - (972886782447 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G011082F01LogUp - q11EdgeS005G011082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (972886782447 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (972886782447 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (972886782447 : Int) = (1 : Int) * 1099511627776 * (972886782447 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G011082F01LogUp - q11EdgeS005G011082F01LogDown) / q11EdgeS005G011082F01LogDown) = N3.frac (1) (972886782447) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (10493225210710306290410901400870243418856143856586828604042922948182095937740506006959586232037126607164243441308356881472165630442167434055 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (6478849332564508296962056483140530123417936367212257435520183673984122996469393769641821125514158865686923599266441213708528670266615689204841870353267727269888 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (2494356993037335694330391746009104097515905501376719112675270714483887353640716601312101133322951163289465585717579867277783538052647040343864120086008074998906880 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-1283884607200847348439170385705504860089699769531052726269709653873762576964453586283225132810526300620475260368201368679503966808589533016 : Int) * 6478849332564508296962056483140530123417936367212257435520183673984122996469393769641821125514158865686923599266441213708528670266615689204841870353267727269888 - (2151523343680354850712512265367089946323355832574361201440137896891593457347417982125714133032983658931251360623848736742380823717518757720827089 : Int) * 10493225210710306290410901400870243418856143856586828604042922948182095937740506006959586232037126607164243441308356881472165630442167434055) * (2494356993037335694330391746009104097515905501376719112675270714483887353640716601312101133322951163289465585717579867277783538052647040343864120086008074998906880 : Int) = (-305193730613512118418285822156667661024888116453597654497808947723708636359819756431725494630325105251796782727777955996712286687015963342641143281631409583971921 : Int) * 10493225210710306290410901400870243418856143856586828604042922948182095937740506006959586232037126607164243441308356881472165630442167434055 * 6478849332564508296962056483140530123417936367212257435520183673984122996469393769641821125514158865686923599266441213708528670266615689204841870353267727269888 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G011082F01LogY * q11EdgeS005G011082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G011082F01LogY) * q11EdgeS005G011082F01LogP6) / ((1 : Rat) - (q11EdgeS005G011082F01LogY ^ 2))))) = N3.frac (-305193730613512118418285822156667661024888116453597654497808947723708636359819756431725494630325105251796782727777955996712286687015963342641143281631409583971921) (2494356993037335694330391746009104097515905501376719112675270714483887353640716601312101133322951163289465585717579867277783538052647040343864120086008074998906880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G011082F01LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (2494356993037335694330391746009104097515905501376719112675270714483887353640716601312101133322951163289465585717579867277783538052647040343864120086008074998906880 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (237880420020803040917433905220899972678747701776191626803900786827458129276343975192270387012763134316393431255109774329927781873001770052324687965966041088000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-305193730613512118418285822156667661024888116453597654497808947723708636359819756431725494630325105251796782727777955996712286687015963342641143281631409583971921 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 2494356993037335694330391746009104097515905501376719112675270714483887353640716601312101133322951163289465585717579867277783538052647040343864120086008074998906880) * (237880420020803040917433905220899972678747701776191626803900786827458129276343975192270387012763134316393431255109774329927781873001770052324687965966041088000000000000000000000 : Int) = (465552885102074145325214310546224769026905879990691947789482881145603449638282154349350851344722468465651490799034883983803530287326229993911849409529207681759186600367123086463 : Int) * 2494356993037335694330391746009104097515905501376719112675270714483887353640716601312101133322951163289465585717579867277783538052647040343864120086008074998906880 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G011082F01LogY * q11EdgeS005G011082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G011082F01LogY) * q11EdgeS005G011082F01LogP6) / ((1 : Rat) - (q11EdgeS005G011082F01LogY ^ 2))))) + ((q11EdgeS005G011082F01LogK : Rat) * L2.lo)) = N3.frac (465552885102074145325214310546224769026905879990691947789482881145603449638282154349350851344722468465651490799034883983803530287326229993911849409529207681759186600367123086463) (237880420020803040917433905220899972678747701776191626803900786827458129276343975192270387012763134316393431255109774329927781873001770052324687965966041088000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (10493225210710306290410901400870243418856143856586828604042922948182095937740506006959586232037126607164243441308356881472165630442167434055 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (6478849332564508296962056483140530123417936367212257435520183673984122996469393769641821125514158865686923599266441213708528670266615689204841870353267727269888 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (831452331012445231443463915336368032505301833792239704225090238161295784546905533770700377774317054429821861905859955759261179350882346781288040028669358332968960 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-1283884607200847348439170385705504860089699769531052726269709653873762576964453586283225132810526300620475260368201368679503966808589533016 : Int) * 6478849332564508296962056483140530123417936367212257435520183673984122996469393769641821125514158865686923599266441213708528670266615689204841870353267727269888 + (2151523343680354850712512265367089946323355832574361201440137896891593457347417982125714133032983658931251360623848736742380823717518757720827089 : Int) * 10493225210710306290410901400870243418856143856586828604042922948182095937740506006959586232037126607164243441308356881472165630442167434055) * (831452331012445231443463915336368032505301833792239704225090238161295784546905533770700377774317054429821861905859955759261179350882346781288040028669358332968960 : Int) = (-101731243537836820581770396094477537463481261264779661837939288488527842484546383301587779039492956150638115776786859644388202107829557236468960264062654849037797 : Int) * 10493225210710306290410901400870243418856143856586828604042922948182095937740506006959586232037126607164243441308356881472165630442167434055 * 6478849332564508296962056483140530123417936367212257435520183673984122996469393769641821125514158865686923599266441213708528670266615689204841870353267727269888 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G011082F01LogY * q11EdgeS005G011082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G011082F01LogY) * q11EdgeS005G011082F01LogP6) / ((1 : Rat) - (q11EdgeS005G011082F01LogY ^ 2))))) = N3.frac (-101731243537836820581770396094477537463481261264779661837939288488527842484546383301587779039492956150638115776786859644388202107829557236468960264062654849037797) (831452331012445231443463915336368032505301833792239704225090238161295784546905533770700377774317054429821861905859955759261179350882346781288040028669358332968960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (831452331012445231443463915336368032505301833792239704225090238161295784546905533770700377774317054429821861905859955759261179350882346781288040028669358332968960 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (972886782447 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (2494356993037335694330391746009104097515905501376719112675270714483887353640716601312101133322951163289465585717579867277783538052647040343864120086008074998906880 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-101731243537836820581770396094477537463481261264779661837939288488527842484546383301587779039492956150638115776786859644388202107829557236468960264062654849037797 : Int) * 972886782447 + (1 : Int) * 831452331012445231443463915336368032505301833792239704225090238161295784546905533770700377774317054429821861905859955759261179350882346781288040028669358332968960) * (2494356993037335694330391746009104097515905501376719112675270714483887353640716601312101133322951163289465585717579867277783538052647040343864120086008074998906880 : Int) = (-305193730610946589938189355070421674083962388228910569935210264083825138123566118525971234693767303864662218548958588397712054458177695725503914397955220061266351 : Int) * 831452331012445231443463915336368032505301833792239704225090238161295784546905533770700377774317054429821861905859955759261179350882346781288040028669358332968960 * 972886782447 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G011082F01LogY * q11EdgeS005G011082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G011082F01LogY) * q11EdgeS005G011082F01LogP6) / ((1 : Rat) - (q11EdgeS005G011082F01LogY ^ 2))))) + ((q11EdgeS005G011082F01LogUp - q11EdgeS005G011082F01LogDown) / q11EdgeS005G011082F01LogDown)) = N3.frac (-305193730610946589938189355070421674083962388228910569935210264083825138123566118525971234693767303864662218548958588397712054458177695725503914397955220061266351) (2494356993037335694330391746009104097515905501376719112675270714483887353640716601312101133322951163289465585717579867277783538052647040343864120086008074998906880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G011082F01LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (2494356993037335694330391746009104097515905501376719112675270714483887353640716601312101133322951163289465585717579867277783538052647040343864120086008074998906880 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (237880420020803040917433905220899972678747701776191626803900786827458129276343975192270387012763134316393431255109774329927781873001770052324687965966041088000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-305193730610946589938189355070421674083962388228910569935210264083825138123566118525971234693767303864662218548958588397712054458177695725503914397955220061266351 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 2494356993037335694330391746009104097515905501376719112675270714483887353640716601312101133322951163289465585717579867277783538052647040343864120086008074998906880) * (237880420020803040917433905220899972678747701776191626803900786827458129276343975192270387012763134316393431255109774329927781873001770052324687965966041088000000000000000000000 : Int) = (465552885102318813187875628187040312585400152552977790385074082941564224591578763278909216403381063664384903310744881264770158265268792785638017040471946276170765957538946990977 : Int) * 2494356993037335694330391746009104097515905501376719112675270714483887353640716601312101133322951163289465585717579867277783538052647040343864120086008074998906880 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G011082F01LogY * q11EdgeS005G011082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G011082F01LogY) * q11EdgeS005G011082F01LogP6) / ((1 : Rat) - (q11EdgeS005G011082F01LogY ^ 2))))) + ((q11EdgeS005G011082F01LogUp - q11EdgeS005G011082F01LogDown) / q11EdgeS005G011082F01LogDown)) + ((q11EdgeS005G011082F01LogK : Rat) * L2.hi)) = N3.frac (465552885102318813187875628187040312585400152552977790385074082941564224591578763278909216403381063664384903310744881264770158265268792785638017040471946276170765957538946990977) (237880420020803040917433905220899972678747701776191626803900786827458129276343975192270387012763134316393431255109774329927781873001770052324687965966041088000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (237880420020803040917433905220899972678747701776191626803900786827458129276343975192270387012763134316393431255109774329927781873001770052324687965966041088000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (2151840872273 : Int) * 237880420020803040917433905220899972678747701776191626803900786827458129276343975192270387012763134316393431255109774329927781873001770052324687965966041088000000000000000000000 ≤ (465552885102074145325214310546224769026905879990691947789482881145603449638282154349350851344722468465651490799034883983803530287326229993911849409529207681759186600367123086463 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (465552885102074145325214310546224769026905879990691947789482881145603449638282154349350851344722468465651490799034883983803530287326229993911849409529207681759186600367123086463 : Int) * 1099511627776 < ((2151840872273 : Int)+1) * 237880420020803040917433905220899972678747701776191626803900786827458129276343975192270387012763134316393431255109774329927781873001770052324687965966041088000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G011082F01LogY * q11EdgeS005G011082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G011082F01LogY) * q11EdgeS005G011082F01LogP6) / ((1 : Rat) - (q11EdgeS005G011082F01LogY ^ 2))))) + ((q11EdgeS005G011082F01LogK : Rat) * L2.lo))) = N3.frac (2151840872273) 1099511627776 := root129_rdn_cert (2151840872273 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (237880420020803040917433905220899972678747701776191626803900786827458129276343975192270387012763134316393431255109774329927781873001770052324687965966041088000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((2151840872275 : Int)-1) * 237880420020803040917433905220899972678747701776191626803900786827458129276343975192270387012763134316393431255109774329927781873001770052324687965966041088000000000000000000000 < (465552885102318813187875628187040312585400152552977790385074082941564224591578763278909216403381063664384903310744881264770158265268792785638017040471946276170765957538946990977 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (465552885102318813187875628187040312585400152552977790385074082941564224591578763278909216403381063664384903310744881264770158265268792785638017040471946276170765957538946990977 : Int) * 1099511627776 ≤ (2151840872275 : Int) * 237880420020803040917433905220899972678747701776191626803900786827458129276343975192270387012763134316393431255109774329927781873001770052324687965966041088000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G011082F01LogY * q11EdgeS005G011082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G011082F01LogY) * q11EdgeS005G011082F01LogP6) / ((1 : Rat) - (q11EdgeS005G011082F01LogY ^ 2))))) + ((q11EdgeS005G011082F01LogUp - q11EdgeS005G011082F01LogDown) / q11EdgeS005G011082F01LogDown)) + ((q11EdgeS005G011082F01LogK : Rat) * L2.hi))) = N3.frac (2151840872275) 1099511627776 := root129_rup_cert (2151840872275 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G011082F01LogPositive.lo = N3.frac (2151840872273) (1099511627776) := by simp only [q11EdgeS005G011082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G011082F01LogPositive.hi = N3.frac (2151840872275) (1099511627776) := by simp only [q11EdgeS005G011082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (2151840872273 : Int) * 1099511627776 = (2151840872273 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G011082F01LogY * q11EdgeS005G011082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G011082F01LogY) * q11EdgeS005G011082F01LogP6) / ((1 : Rat) - (q11EdgeS005G011082F01LogY ^ 2))))) + ((q11EdgeS005G011082F01LogK : Rat) * L2.lo))) = q11EdgeS005G011082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (2151840872275 : Int) * 1099511627776 = (2151840872275 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G011082F01LogY * q11EdgeS005G011082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G011082F01LogY) * q11EdgeS005G011082F01LogP6) / ((1 : Rat) - (q11EdgeS005G011082F01LogY ^ 2))))) + ((q11EdgeS005G011082F01LogUp - q11EdgeS005G011082F01LogDown) / q11EdgeS005G011082F01LogDown)) + ((q11EdgeS005G011082F01LogK : Rat) * L2.hi))) = q11EdgeS005G011082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G011082F01LogValue : QI := ⟨((2151840872273 : Rat) / 1099511627776), ((2151840872275 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G011082F01LogValue_exact : logI q11EdgeS005G011082F01LogArgument = q11EdgeS005G011082F01LogValue := by
  refine q11LogI082_exact q11EdgeS005G011082F01LogArgument q11EdgeS005G011082F01LogK q11EdgeS005G011082F01LogPositive q11EdgeS005G011082F01LogValue q11EdgeS005G011082F01LogK_exact q11EdgeS005G011082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G011082F01LogArgument = N3.frac (4023124815884580348087821981377911503747801) (568343690507555038615793327924970025000000) := by simp only [q11EdgeS005G011082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (568343690507555038615793327924970025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 568343690507555038615793327924970025000000 < (4023124815884580348087821981377911503747801 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G011082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G011082F01LogPositive.lo = N3.frac (2151840872273) (1099511627776) := by simp only [q11EdgeS005G011082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G011082F01LogPositive.hi = N3.frac (2151840872275) (1099511627776) := by simp only [q11EdgeS005G011082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G011082F01LogValue.lo = N3.frac (2151840872273) (1099511627776) := by simp only [q11EdgeS005G011082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G011082F01LogValue.hi = N3.frac (2151840872275) (1099511627776) := by simp only [q11EdgeS005G011082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (2151840872273 : Int) * 1099511627776 = (2151840872273 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G011082F01LogPositive.lo = q11EdgeS005G011082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2151840872275 : Int) * 1099511627776 = (2151840872275 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G011082F01LogPositive.hi = q11EdgeS005G011082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G011082F01AtanMagnitude : Rat := ((1816532455319105637349 : Rat) / 850490831612500000000)
def q11EdgeS005G011082F01AtanReduced : Rat := ((850490831612500000000 : Rat) / 1816532455319105637349)
def q11EdgeS005G011082F01AtanRatio : Rat := ((-115550792094105637349 : Rat) / 4483555742250711274698)
def q11EdgeS005G011082F01AtanDown : Rat := ((-14168379609 : Rat) / 549755813888)
def q11EdgeS005G011082F01AtanUp : Rat := ((-28336759217 : Rat) / 1099511627776)
def q11EdgeS005G011082F01AtanIndex : Nat := 2
theorem q11EdgeS005G011082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G011082F01AtanArgument = q11EdgeS005G011082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS005G011082F01AtanArgument = N3.frac (1816532455319105637349) (850490831612500000000) := by simp only [q11EdgeS005G011082F01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (850490831612500000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 850490831612500000000 ≤ (1816532455319105637349 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G011082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G011082F01AtanMagnitude = N3.frac (1816532455319105637349) (850490831612500000000) := by simp only [q11EdgeS005G011082F01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (850490831612500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (850490831612500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1816532455319105637349 : Int) * 850490831612500000000 = (1816532455319105637349 : Int) * 850490831612500000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G011082F01AtanArgument = q11EdgeS005G011082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G011082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS005G011082F01AtanMagnitude = q11EdgeS005G011082F01AtanReduced := by
  have hBridge1 : q11EdgeS005G011082F01AtanMagnitude = N3.frac (1816532455319105637349) (850490831612500000000) := by simp only [q11EdgeS005G011082F01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (850490831612500000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 850490831612500000000 < (1816532455319105637349 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G011082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (850490831612500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1816532455319105637349 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1816532455319105637349 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 850490831612500000000 * (1816532455319105637349 : Int) = (850490831612500000000 : Int) * 1 * (1816532455319105637349 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G011082F01AtanMagnitude) = N3.frac (850490831612500000000) (1816532455319105637349) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G011082F01AtanReduced = N3.frac (850490831612500000000) (1816532455319105637349) := by simp only [q11EdgeS005G011082F01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (1816532455319105637349 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1816532455319105637349 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (850490831612500000000 : Int) * 1816532455319105637349 = (850490831612500000000 : Int) * 1816532455319105637349 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G011082F01AtanMagnitude) = q11EdgeS005G011082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G011082F01AtanIndex_exact : atIdx q11EdgeS005G011082F01AtanReduced = q11EdgeS005G011082F01AtanIndex := by
  have hBridge1 : q11EdgeS005G011082F01AtanReduced = N3.frac (850490831612500000000) (1816532455319105637349) := by simp only [q11EdgeS005G011082F01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (1816532455319105637349 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 1816532455319105637349 ≤ (850490831612500000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G011082F01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (1816532455319105637349 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 1816532455319105637349 ≤ (850490831612500000000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G011082F01AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (1816532455319105637349 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (850490831612500000000 : Int) * 8 < (5 : Int) * 1816532455319105637349 := by decide +kernel
  have hBridge37 : q11EdgeS005G011082F01AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G011082F01AtanIndex]
theorem q11EdgeS005G011082F01AtanRatio_exact : (q11EdgeS005G011082F01AtanReduced - (q11EdgeS005G011082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS005G011082F01AtanReduced * ((q11EdgeS005G011082F01AtanIndex : Rat) / 4)) = q11EdgeS005G011082F01AtanRatio := by
  have hBridge1 : q11EdgeS005G011082F01AtanReduced = N3.frac (850490831612500000000) (1816532455319105637349) := by simp only [q11EdgeS005G011082F01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G011082F01AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G011082F01AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G011082F01AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G011082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1816532455319105637349 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3633064910638211274698 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((850490831612500000000 : Int) * 2 - (1 : Int) * 1816532455319105637349) * (3633064910638211274698 : Int) = (-115550792094105637349 : Int) * 1816532455319105637349 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G011082F01AtanReduced - ((q11EdgeS005G011082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (-115550792094105637349) (3633064910638211274698) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1816532455319105637349 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1816532455319105637349 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (850490831612500000000 : Int) * (1 : Int) * (1816532455319105637349 : Int) = (425245415806250000000 : Int) * 1816532455319105637349 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G011082F01AtanReduced * ((q11EdgeS005G011082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (425245415806250000000) (1816532455319105637349) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1816532455319105637349 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1816532455319105637349 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1816532455319105637349 + (425245415806250000000 : Int) * 1) * (1816532455319105637349 : Int) = (2241777871125355637349 : Int) * 1 * 1816532455319105637349 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G011082F01AtanReduced * ((q11EdgeS005G011082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2241777871125355637349) (1816532455319105637349) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3633064910638211274698 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1816532455319105637349 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4483555742250711274698 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2241777871125355637349 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-115550792094105637349 : Int) * 1816532455319105637349 * (4483555742250711274698 : Int) = (-115550792094105637349 : Int) * 3633064910638211274698 * (2241777871125355637349 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G011082F01AtanReduced - ((q11EdgeS005G011082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G011082F01AtanReduced * ((q11EdgeS005G011082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-115550792094105637349) (4483555742250711274698) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G011082F01AtanRatio = N3.frac (-115550792094105637349) (4483555742250711274698) := by simp only [q11EdgeS005G011082F01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (4483555742250711274698 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (4483555742250711274698 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-115550792094105637349 : Int) * 4483555742250711274698 = (-115550792094105637349 : Int) * 4483555742250711274698 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G011082F01AtanReduced - ((q11EdgeS005G011082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G011082F01AtanReduced * ((q11EdgeS005G011082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G011082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G011082F01AtanDown_exact : rdn q11EdgeS005G011082F01AtanRatio = q11EdgeS005G011082F01AtanDown := by
  have hBridge1 : q11EdgeS005G011082F01AtanRatio = N3.frac (-115550792094105637349) (4483555742250711274698) := by simp only [q11EdgeS005G011082F01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (4483555742250711274698 : Nat) := by decide +kernel
  have hInt3 : (-28336759218 : Int) * 4483555742250711274698 ≤ (-115550792094105637349 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-115550792094105637349 : Int) * 1099511627776 < ((-28336759218 : Int)+1) * 4483555742250711274698 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G011082F01AtanRatio) = N3.frac (-28336759218) 1099511627776 := root129_rdn_cert (-28336759218 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G011082F01AtanDown = N3.frac (-14168379609) (549755813888) := by simp only [q11EdgeS005G011082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-28336759218 : Int) * 549755813888 = (-14168379609 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G011082F01AtanRatio) = q11EdgeS005G011082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G011082F01AtanUp_exact : rup q11EdgeS005G011082F01AtanRatio = q11EdgeS005G011082F01AtanUp := by
  have hBridge1 : q11EdgeS005G011082F01AtanRatio = N3.frac (-115550792094105637349) (4483555742250711274698) := by simp only [q11EdgeS005G011082F01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (4483555742250711274698 : Nat) := by decide +kernel
  have hInt3 : ((-28336759217 : Int)-1) * 4483555742250711274698 < (-115550792094105637349 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-115550792094105637349 : Int) * 1099511627776 ≤ (-28336759217 : Int) * 4483555742250711274698 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G011082F01AtanRatio) = N3.frac (-28336759217) 1099511627776 := root129_rup_cert (-28336759217 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G011082F01AtanUp = N3.frac (-28336759217) (1099511627776) := by simp only [q11EdgeS005G011082F01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-28336759217 : Int) * 1099511627776 = (-28336759217 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G011082F01AtanRatio) = q11EdgeS005G011082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G011082F01AtanH0 : Rat := ((970650567785743415808232369723544100573446765195970994851316574235948231744608444994148349720125271901512413217069688013 : Rat) / (385 * 2 ^ 390))
def q11EdgeS005G011082F01AtanH1 : Rat := ((3211044679411973952287252979668052490292490029846341808430788765355228982904184341141608230517801 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS005G011082F01AtanH2 : Rat := ((2124729880483982106378689733983313715549224614571279481780785872180917613 : Rat) / (385 * 2 ^ 234))
def q11EdgeS005G011082F01AtanH3 : Rat := ((1004263584980186258771428067571286561846519649831 : Rat) / (77 * 2 ^ 156))
def q11EdgeS005G011082F01AtanH4 : Rat := ((3322739317113527687506055 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G011082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G011082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G011082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G011082F01AtanP1 : Rat := ((200742980744726992881 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G011082F01AtanP2 : Rat := ((40297744318277832229359744685577024680161 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G011082F01AtanP3 : Rat := ((8089489311739978455700172001076401893472764462139422348933841 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G011082F01AtanP4 : Rat := ((1623908197141293309408155039109955491489466364225351197766674446870084904346985921 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G011082F01AtanP5 : Rat := ((325988171949938968356496565839689021163544216451065064103193647693459500444891241091067929942374228401 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G011082F01AtanP6 : Rat := ((65439837324755350337061224962038478639847966823468477163647175434302090943790228970603763275910431819299313714629395013281 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G011082F01AtanH6_exact : hsum (-q11EdgeS005G011082F01AtanDown ^ 2) 6 0 = q11EdgeS005G011082F01AtanH6 := by
  have hBridge1 : q11EdgeS005G011082F01AtanDown = N3.frac (-14168379609) (549755813888) := by simp only [q11EdgeS005G011082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-14168379609 : Int) * (-14168379609 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (200742980744726992881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G011082F01AtanDown * q11EdgeS005G011082F01AtanDown) = N3.frac (200742980744726992881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082F01AtanDown ^ 2) = (q11EdgeS005G011082F01AtanDown * q11EdgeS005G011082F01AtanDown) := pow_two q11EdgeS005G011082F01AtanDown
  have hBridge8 : (q11EdgeS005G011082F01AtanDown ^ 2) = N3.frac (200742980744726992881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G011082F01AtanDown ^ 2)) = N3.frac (-200742980744726992881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (200742980744726992881) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G011082F01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G011082F01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G011082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G011082F01AtanH5_exact : hsum (-q11EdgeS005G011082F01AtanDown ^ 2) 5 1 = q11EdgeS005G011082F01AtanH5 := by
  have hBridge1 : q11EdgeS005G011082F01AtanDown = N3.frac (-14168379609) (549755813888) := by simp only [q11EdgeS005G011082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-14168379609 : Int) * (-14168379609 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (200742980744726992881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G011082F01AtanDown * q11EdgeS005G011082F01AtanDown) = N3.frac (200742980744726992881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082F01AtanDown ^ 2) = (q11EdgeS005G011082F01AtanDown * q11EdgeS005G011082F01AtanDown) := pow_two q11EdgeS005G011082F01AtanDown
  have hBridge8 : (q11EdgeS005G011082F01AtanDown ^ 2) = N3.frac (200742980744726992881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G011082F01AtanDown ^ 2)) = N3.frac (-200742980744726992881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (200742980744726992881) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G011082F01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G011082F01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G011082F01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G011082F01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-200742980744726992881 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G011082F01AtanDown ^ 2)) * q11EdgeS005G011082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G011082F01AtanDown ^ 2)) * q11EdgeS005G011082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G011082F01AtanDown ^ 2)) * q11EdgeS005G011082F01AtanH6)) = q11EdgeS005G011082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G011082F01AtanDown ^ 2) 5 0 q11EdgeS005G011082F01AtanH6 q11EdgeS005G011082F01AtanH5 q11EdgeS005G011082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_f7dc4d0b4914ce11 : q11EdgeS005G011082F01AtanH4 = N3.frac (3322739317113527687506055) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G011082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082F01AtanH4_exact : hsum (-q11EdgeS005G011082F01AtanDown ^ 2) 4 2 = q11EdgeS005G011082F01AtanH4 := by
  have hBridge1 : q11EdgeS005G011082F01AtanDown = N3.frac (-14168379609) (549755813888) := by simp only [q11EdgeS005G011082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-14168379609 : Int) * (-14168379609 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (200742980744726992881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G011082F01AtanDown * q11EdgeS005G011082F01AtanDown) = N3.frac (200742980744726992881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082F01AtanDown ^ 2) = (q11EdgeS005G011082F01AtanDown * q11EdgeS005G011082F01AtanDown) := pow_two q11EdgeS005G011082F01AtanDown
  have hBridge8 : (q11EdgeS005G011082F01AtanDown ^ 2) = N3.frac (200742980744726992881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G011082F01AtanDown ^ 2)) = N3.frac (-200742980744726992881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (200742980744726992881) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G011082F01AtanH4 = N3.frac (3322739317113527687506055) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_f7dc4d0b4914ce11
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G011082F01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G011082F01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-200742980744726992881 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-200742980744726992881 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G011082F01AtanDown ^ 2)) * q11EdgeS005G011082F01AtanH5) = N3.frac (-200742980744726992881) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-200742980744726992881 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3322739317113527687506055 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G011082F01AtanDown ^ 2)) * q11EdgeS005G011082F01AtanH5)) = N3.frac (3322739317113527687506055) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3322739317113527687506055 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3322739317113527687506055 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G011082F01AtanDown ^ 2)) * q11EdgeS005G011082F01AtanH5)) = q11EdgeS005G011082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G011082F01AtanDown ^ 2) 4 1 q11EdgeS005G011082F01AtanH5 q11EdgeS005G011082F01AtanH4 q11EdgeS005G011082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_3b758bf1440b8e4e : q11EdgeS005G011082F01AtanH3 = N3.frac (1004263584980186258771428067571286561846519649831) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G011082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082F01AtanH3_exact : hsum (-q11EdgeS005G011082F01AtanDown ^ 2) 3 3 = q11EdgeS005G011082F01AtanH3 := by
  have hBridge1 : q11EdgeS005G011082F01AtanDown = N3.frac (-14168379609) (549755813888) := by simp only [q11EdgeS005G011082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-14168379609 : Int) * (-14168379609 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (200742980744726992881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G011082F01AtanDown * q11EdgeS005G011082F01AtanDown) = N3.frac (200742980744726992881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082F01AtanDown ^ 2) = (q11EdgeS005G011082F01AtanDown * q11EdgeS005G011082F01AtanDown) := pow_two q11EdgeS005G011082F01AtanDown
  have hBridge8 : (q11EdgeS005G011082F01AtanDown ^ 2) = N3.frac (200742980744726992881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G011082F01AtanDown ^ 2)) = N3.frac (-200742980744726992881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (200742980744726992881) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G011082F01AtanH3 = N3.frac (1004263584980186258771428067571286561846519649831) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_3b758bf1440b8e4e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G011082F01AtanH4 = N3.frac (3322739317113527687506055) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_f7dc4d0b4914ce11
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-200742980744726992881 : Int) * (3322739317113527687506055 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-74112954972785356229322131594002023847710495 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G011082F01AtanDown ^ 2)) * q11EdgeS005G011082F01AtanH4) = N3.frac (-74112954972785356229322131594002023847710495) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-74112954972785356229322131594002023847710495 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1004263584980186258771428067571286561846519649831 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G011082F01AtanDown ^ 2)) * q11EdgeS005G011082F01AtanH4)) = N3.frac (1004263584980186258771428067571286561846519649831) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1004263584980186258771428067571286561846519649831 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1004263584980186258771428067571286561846519649831 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G011082F01AtanDown ^ 2)) * q11EdgeS005G011082F01AtanH4)) = q11EdgeS005G011082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G011082F01AtanDown ^ 2) 3 2 q11EdgeS005G011082F01AtanH4 q11EdgeS005G011082F01AtanH3 q11EdgeS005G011082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_25c7eb54bee0db2d : q11EdgeS005G011082F01AtanH2 = N3.frac (2124729880483982106378689733983313715549224614571279481780785872180917613) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G011082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082F01AtanH2_exact : hsum (-q11EdgeS005G011082F01AtanDown ^ 2) 2 4 = q11EdgeS005G011082F01AtanH2 := by
  have hBridge1 : q11EdgeS005G011082F01AtanDown = N3.frac (-14168379609) (549755813888) := by simp only [q11EdgeS005G011082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-14168379609 : Int) * (-14168379609 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (200742980744726992881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G011082F01AtanDown * q11EdgeS005G011082F01AtanDown) = N3.frac (200742980744726992881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082F01AtanDown ^ 2) = (q11EdgeS005G011082F01AtanDown * q11EdgeS005G011082F01AtanDown) := pow_two q11EdgeS005G011082F01AtanDown
  have hBridge8 : (q11EdgeS005G011082F01AtanDown ^ 2) = N3.frac (200742980744726992881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G011082F01AtanDown ^ 2)) = N3.frac (-200742980744726992881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (200742980744726992881) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G011082F01AtanH2 = N3.frac (2124729880483982106378689733983313715549224614571279481780785872180917613) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_25c7eb54bee0db2d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G011082F01AtanH3 = N3.frac (1004263584980186258771428067571286561846519649831) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_3b758bf1440b8e4e
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-200742980744726992881 : Int) * (1004263584980186258771428067571286561846519649831 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-201598865502308030243014319602024761143389771439915441854317749853111 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G011082F01AtanDown ^ 2)) * q11EdgeS005G011082F01AtanH3) = N3.frac (-201598865502308030243014319602024761143389771439915441854317749853111) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-201598865502308030243014319602024761143389771439915441854317749853111 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2124729880483982106378689733983313715549224614571279481780785872180917613 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G011082F01AtanDown ^ 2)) * q11EdgeS005G011082F01AtanH3)) = N3.frac (2124729880483982106378689733983313715549224614571279481780785872180917613) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2124729880483982106378689733983313715549224614571279481780785872180917613 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2124729880483982106378689733983313715549224614571279481780785872180917613 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G011082F01AtanDown ^ 2)) * q11EdgeS005G011082F01AtanH3)) = q11EdgeS005G011082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G011082F01AtanDown ^ 2) 2 3 q11EdgeS005G011082F01AtanH3 q11EdgeS005G011082F01AtanH2 q11EdgeS005G011082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_0562c74cf584d93c : q11EdgeS005G011082F01AtanH1 = N3.frac (3211044679411973952287252979668052490292490029846341808430788765355228982904184341141608230517801) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G011082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082F01AtanH1_exact : hsum (-q11EdgeS005G011082F01AtanDown ^ 2) 1 5 = q11EdgeS005G011082F01AtanH1 := by
  have hBridge1 : q11EdgeS005G011082F01AtanDown = N3.frac (-14168379609) (549755813888) := by simp only [q11EdgeS005G011082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-14168379609 : Int) * (-14168379609 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (200742980744726992881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G011082F01AtanDown * q11EdgeS005G011082F01AtanDown) = N3.frac (200742980744726992881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082F01AtanDown ^ 2) = (q11EdgeS005G011082F01AtanDown * q11EdgeS005G011082F01AtanDown) := pow_two q11EdgeS005G011082F01AtanDown
  have hBridge8 : (q11EdgeS005G011082F01AtanDown ^ 2) = N3.frac (200742980744726992881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G011082F01AtanDown ^ 2)) = N3.frac (-200742980744726992881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (200742980744726992881) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G011082F01AtanH1 = N3.frac (3211044679411973952287252979668052490292490029846341808430788765355228982904184341141608230517801) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_0562c74cf584d93c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G011082F01AtanH2 = N3.frac (2124729880483982106378689733983313715549224614571279481780785872180917613) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_25c7eb54bee0db2d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-200742980744726992881 : Int) * (2124729880483982106378689733983313715549224614571279481780785872180917613 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-426524609485742104878377708666831519744522743031007124126425886218717190202370347120698513053 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G011082F01AtanDown ^ 2)) * q11EdgeS005G011082F01AtanH2) = N3.frac (-426524609485742104878377708666831519744522743031007124126425886218717190202370347120698513053) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-426524609485742104878377708666831519744522743031007124126425886218717190202370347120698513053 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3211044679411973952287252979668052490292490029846341808430788765355228982904184341141608230517801 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G011082F01AtanDown ^ 2)) * q11EdgeS005G011082F01AtanH2)) = N3.frac (3211044679411973952287252979668052490292490029846341808430788765355228982904184341141608230517801) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3211044679411973952287252979668052490292490029846341808430788765355228982904184341141608230517801 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3211044679411973952287252979668052490292490029846341808430788765355228982904184341141608230517801 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G011082F01AtanDown ^ 2)) * q11EdgeS005G011082F01AtanH2)) = q11EdgeS005G011082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G011082F01AtanDown ^ 2) 1 4 q11EdgeS005G011082F01AtanH2 q11EdgeS005G011082F01AtanH1 q11EdgeS005G011082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_4a045db6f0ce7b72 : q11EdgeS005G011082F01AtanH0 = N3.frac (970650567785743415808232369723544100573446765195970994851316574235948231744608444994148349720125271901512413217069688013) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G011082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082F01AtanH0_exact : hsum (-q11EdgeS005G011082F01AtanDown ^ 2) 0 6 = q11EdgeS005G011082F01AtanH0 := by
  have hBridge1 : q11EdgeS005G011082F01AtanDown = N3.frac (-14168379609) (549755813888) := by simp only [q11EdgeS005G011082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-14168379609 : Int) * (-14168379609 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (200742980744726992881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G011082F01AtanDown * q11EdgeS005G011082F01AtanDown) = N3.frac (200742980744726992881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082F01AtanDown ^ 2) = (q11EdgeS005G011082F01AtanDown * q11EdgeS005G011082F01AtanDown) := pow_two q11EdgeS005G011082F01AtanDown
  have hBridge8 : (q11EdgeS005G011082F01AtanDown ^ 2) = N3.frac (200742980744726992881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G011082F01AtanDown ^ 2)) = N3.frac (-200742980744726992881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (200742980744726992881) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G011082F01AtanH0 = N3.frac (970650567785743415808232369723544100573446765195970994851316574235948231744608444994148349720125271901512413217069688013) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_4a045db6f0ce7b72
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G011082F01AtanH1 = N3.frac (3211044679411973952287252979668052490292490029846341808430788765355228982904184341141608230517801) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_0562c74cf584d93c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-200742980744726992881 : Int) * (3211044679411973952287252979668052490292490029846341808430788765355228982904184341141608230517801 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-214864893416551982323178343994543583718010428297611046929375244666352705082824471099170800239049487962900464090258227 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G011082F01AtanDown ^ 2)) * q11EdgeS005G011082F01AtanH1) = N3.frac (-214864893416551982323178343994543583718010428297611046929375244666352705082824471099170800239049487962900464090258227) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-214864893416551982323178343994543583718010428297611046929375244666352705082824471099170800239049487962900464090258227 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (970650567785743415808232369723544100573446765195970994851316574235948231744608444994148349720125271901512413217069688013 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G011082F01AtanDown ^ 2)) * q11EdgeS005G011082F01AtanH1)) = N3.frac (970650567785743415808232369723544100573446765195970994851316574235948231744608444994148349720125271901512413217069688013) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (970650567785743415808232369723544100573446765195970994851316574235948231744608444994148349720125271901512413217069688013 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (970650567785743415808232369723544100573446765195970994851316574235948231744608444994148349720125271901512413217069688013 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G011082F01AtanDown ^ 2)) * q11EdgeS005G011082F01AtanH1)) = q11EdgeS005G011082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G011082F01AtanDown ^ 2) 0 5 q11EdgeS005G011082F01AtanH1 q11EdgeS005G011082F01AtanH0 q11EdgeS005G011082F01AtanH1_exact hBridge33
theorem q11EdgeS005G011082F01AtanP0_exact : (q11EdgeS005G011082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G011082F01AtanP0 := by
  have hBridge1 : q11EdgeS005G011082F01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G011082F01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G011082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_2ff49cc546cd8b9d : q11EdgeS005G011082F01AtanP1 = N3.frac (200742980744726992881) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G011082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082F01AtanP1_exact : (q11EdgeS005G011082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G011082F01AtanP1 := by
  have hBridge1 : q11EdgeS005G011082F01AtanP1 = N3.frac (200742980744726992881) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_2ff49cc546cd8b9d
  have hBridge2 : q11EdgeS005G011082F01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G011082F01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G011082F01AtanDown = N3.frac (-14168379609) (549755813888) := by simp only [q11EdgeS005G011082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-14168379609 : Int) * (-14168379609 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (200742980744726992881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G011082F01AtanDown * q11EdgeS005G011082F01AtanDown) = N3.frac (200742980744726992881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082F01AtanDown ^ 2) = (q11EdgeS005G011082F01AtanDown * q11EdgeS005G011082F01AtanDown) := pow_two q11EdgeS005G011082F01AtanDown
  have hBridge10 : (q11EdgeS005G011082F01AtanDown ^ 2) = N3.frac (200742980744726992881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (200742980744726992881 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (200742980744726992881 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G011082F01AtanP0 * (q11EdgeS005G011082F01AtanDown ^ 2)) = N3.frac (200742980744726992881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (200742980744726992881 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (200742980744726992881 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G011082F01AtanP0 * (q11EdgeS005G011082F01AtanDown ^ 2)) = q11EdgeS005G011082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082F01AtanDown ^ 2) 0 q11EdgeS005G011082F01AtanP0 q11EdgeS005G011082F01AtanP1 q11EdgeS005G011082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e8a8b2dc130f1620 : q11EdgeS005G011082F01AtanP2 = N3.frac (40297744318277832229359744685577024680161) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G011082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082F01AtanP2_exact : (q11EdgeS005G011082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G011082F01AtanP2 := by
  have hBridge1 : q11EdgeS005G011082F01AtanP2 = N3.frac (40297744318277832229359744685577024680161) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_e8a8b2dc130f1620
  have hBridge2 : q11EdgeS005G011082F01AtanP1 = N3.frac (200742980744726992881) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_2ff49cc546cd8b9d
  have hBridge3 : q11EdgeS005G011082F01AtanDown = N3.frac (-14168379609) (549755813888) := by simp only [q11EdgeS005G011082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-14168379609 : Int) * (-14168379609 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (200742980744726992881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G011082F01AtanDown * q11EdgeS005G011082F01AtanDown) = N3.frac (200742980744726992881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082F01AtanDown ^ 2) = (q11EdgeS005G011082F01AtanDown * q11EdgeS005G011082F01AtanDown) := pow_two q11EdgeS005G011082F01AtanDown
  have hBridge10 : (q11EdgeS005G011082F01AtanDown ^ 2) = N3.frac (200742980744726992881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (200742980744726992881 : Int) * (200742980744726992881 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (40297744318277832229359744685577024680161 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G011082F01AtanP1 * (q11EdgeS005G011082F01AtanDown ^ 2)) = N3.frac (40297744318277832229359744685577024680161) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (40297744318277832229359744685577024680161 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (40297744318277832229359744685577024680161 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G011082F01AtanP1 * (q11EdgeS005G011082F01AtanDown ^ 2)) = q11EdgeS005G011082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082F01AtanDown ^ 2) 1 q11EdgeS005G011082F01AtanP1 q11EdgeS005G011082F01AtanP2 q11EdgeS005G011082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_d9f3fc9cf02eeaad : q11EdgeS005G011082F01AtanP3 = N3.frac (8089489311739978455700172001076401893472764462139422348933841) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G011082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082F01AtanP3_exact : (q11EdgeS005G011082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G011082F01AtanP3 := by
  have hBridge1 : q11EdgeS005G011082F01AtanP3 = N3.frac (8089489311739978455700172001076401893472764462139422348933841) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_d9f3fc9cf02eeaad
  have hBridge2 : q11EdgeS005G011082F01AtanP2 = N3.frac (40297744318277832229359744685577024680161) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_e8a8b2dc130f1620
  have hBridge3 : q11EdgeS005G011082F01AtanDown = N3.frac (-14168379609) (549755813888) := by simp only [q11EdgeS005G011082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-14168379609 : Int) * (-14168379609 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (200742980744726992881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G011082F01AtanDown * q11EdgeS005G011082F01AtanDown) = N3.frac (200742980744726992881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082F01AtanDown ^ 2) = (q11EdgeS005G011082F01AtanDown * q11EdgeS005G011082F01AtanDown) := pow_two q11EdgeS005G011082F01AtanDown
  have hBridge10 : (q11EdgeS005G011082F01AtanDown ^ 2) = N3.frac (200742980744726992881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (40297744318277832229359744685577024680161 : Int) * (200742980744726992881 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (8089489311739978455700172001076401893472764462139422348933841 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G011082F01AtanP2 * (q11EdgeS005G011082F01AtanDown ^ 2)) = N3.frac (8089489311739978455700172001076401893472764462139422348933841) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8089489311739978455700172001076401893472764462139422348933841 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (8089489311739978455700172001076401893472764462139422348933841 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G011082F01AtanP2 * (q11EdgeS005G011082F01AtanDown ^ 2)) = q11EdgeS005G011082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082F01AtanDown ^ 2) 2 q11EdgeS005G011082F01AtanP2 q11EdgeS005G011082F01AtanP3 q11EdgeS005G011082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f9fb70902e6bc0d8 : q11EdgeS005G011082F01AtanP4 = N3.frac (1623908197141293309408155039109955491489466364225351197766674446870084904346985921) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G011082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082F01AtanP4_exact : (q11EdgeS005G011082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G011082F01AtanP4 := by
  have hBridge1 : q11EdgeS005G011082F01AtanP4 = N3.frac (1623908197141293309408155039109955491489466364225351197766674446870084904346985921) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_f9fb70902e6bc0d8
  have hBridge2 : q11EdgeS005G011082F01AtanP3 = N3.frac (8089489311739978455700172001076401893472764462139422348933841) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_d9f3fc9cf02eeaad
  have hBridge3 : q11EdgeS005G011082F01AtanDown = N3.frac (-14168379609) (549755813888) := by simp only [q11EdgeS005G011082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-14168379609 : Int) * (-14168379609 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (200742980744726992881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G011082F01AtanDown * q11EdgeS005G011082F01AtanDown) = N3.frac (200742980744726992881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082F01AtanDown ^ 2) = (q11EdgeS005G011082F01AtanDown * q11EdgeS005G011082F01AtanDown) := pow_two q11EdgeS005G011082F01AtanDown
  have hBridge10 : (q11EdgeS005G011082F01AtanDown ^ 2) = N3.frac (200742980744726992881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8089489311739978455700172001076401893472764462139422348933841 : Int) * (200742980744726992881 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (1623908197141293309408155039109955491489466364225351197766674446870084904346985921 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G011082F01AtanP3 * (q11EdgeS005G011082F01AtanDown ^ 2)) = N3.frac (1623908197141293309408155039109955491489466364225351197766674446870084904346985921) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1623908197141293309408155039109955491489466364225351197766674446870084904346985921 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (1623908197141293309408155039109955491489466364225351197766674446870084904346985921 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G011082F01AtanP3 * (q11EdgeS005G011082F01AtanDown ^ 2)) = q11EdgeS005G011082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082F01AtanDown ^ 2) 3 q11EdgeS005G011082F01AtanP3 q11EdgeS005G011082F01AtanP4 q11EdgeS005G011082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_4e7981f3ec3c247a : q11EdgeS005G011082F01AtanP5 = N3.frac (325988171949938968356496565839689021163544216451065064103193647693459500444891241091067929942374228401) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G011082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082F01AtanP5_exact : (q11EdgeS005G011082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G011082F01AtanP5 := by
  have hBridge1 : q11EdgeS005G011082F01AtanP5 = N3.frac (325988171949938968356496565839689021163544216451065064103193647693459500444891241091067929942374228401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_4e7981f3ec3c247a
  have hBridge2 : q11EdgeS005G011082F01AtanP4 = N3.frac (1623908197141293309408155039109955491489466364225351197766674446870084904346985921) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_f9fb70902e6bc0d8
  have hBridge3 : q11EdgeS005G011082F01AtanDown = N3.frac (-14168379609) (549755813888) := by simp only [q11EdgeS005G011082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-14168379609 : Int) * (-14168379609 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (200742980744726992881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G011082F01AtanDown * q11EdgeS005G011082F01AtanDown) = N3.frac (200742980744726992881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082F01AtanDown ^ 2) = (q11EdgeS005G011082F01AtanDown * q11EdgeS005G011082F01AtanDown) := pow_two q11EdgeS005G011082F01AtanDown
  have hBridge10 : (q11EdgeS005G011082F01AtanDown ^ 2) = N3.frac (200742980744726992881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1623908197141293309408155039109955491489466364225351197766674446870084904346985921 : Int) * (200742980744726992881 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (325988171949938968356496565839689021163544216451065064103193647693459500444891241091067929942374228401 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G011082F01AtanP4 * (q11EdgeS005G011082F01AtanDown ^ 2)) = N3.frac (325988171949938968356496565839689021163544216451065064103193647693459500444891241091067929942374228401) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (325988171949938968356496565839689021163544216451065064103193647693459500444891241091067929942374228401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (325988171949938968356496565839689021163544216451065064103193647693459500444891241091067929942374228401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G011082F01AtanP4 * (q11EdgeS005G011082F01AtanDown ^ 2)) = q11EdgeS005G011082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082F01AtanDown ^ 2) 4 q11EdgeS005G011082F01AtanP4 q11EdgeS005G011082F01AtanP5 q11EdgeS005G011082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_6e168ef11f6d8909 : q11EdgeS005G011082F01AtanP6 = N3.frac (65439837324755350337061224962038478639847966823468477163647175434302090943790228970603763275910431819299313714629395013281) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G011082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082F01AtanP6_exact : (q11EdgeS005G011082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G011082F01AtanP6 := by
  have hBridge1 : q11EdgeS005G011082F01AtanP6 = N3.frac (65439837324755350337061224962038478639847966823468477163647175434302090943790228970603763275910431819299313714629395013281) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_6e168ef11f6d8909
  have hBridge2 : q11EdgeS005G011082F01AtanP5 = N3.frac (325988171949938968356496565839689021163544216451065064103193647693459500444891241091067929942374228401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_4e7981f3ec3c247a
  have hBridge3 : q11EdgeS005G011082F01AtanDown = N3.frac (-14168379609) (549755813888) := by simp only [q11EdgeS005G011082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-14168379609 : Int) * (-14168379609 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (200742980744726992881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G011082F01AtanDown * q11EdgeS005G011082F01AtanDown) = N3.frac (200742980744726992881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082F01AtanDown ^ 2) = (q11EdgeS005G011082F01AtanDown * q11EdgeS005G011082F01AtanDown) := pow_two q11EdgeS005G011082F01AtanDown
  have hBridge10 : (q11EdgeS005G011082F01AtanDown ^ 2) = N3.frac (200742980744726992881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (325988171949938968356496565839689021163544216451065064103193647693459500444891241091067929942374228401 : Int) * (200742980744726992881 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (65439837324755350337061224962038478639847966823468477163647175434302090943790228970603763275910431819299313714629395013281 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G011082F01AtanP5 * (q11EdgeS005G011082F01AtanDown ^ 2)) = N3.frac (65439837324755350337061224962038478639847966823468477163647175434302090943790228970603763275910431819299313714629395013281) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (65439837324755350337061224962038478639847966823468477163647175434302090943790228970603763275910431819299313714629395013281 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (65439837324755350337061224962038478639847966823468477163647175434302090943790228970603763275910431819299313714629395013281 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G011082F01AtanP5 * (q11EdgeS005G011082F01AtanDown ^ 2)) = q11EdgeS005G011082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082F01AtanDown ^ 2) 5 q11EdgeS005G011082F01AtanP5 q11EdgeS005G011082F01AtanP6 q11EdgeS005G011082F01AtanP5_exact hBridge19
def q11EdgeS005G011082F01AtanSeries : QI := ⟨((-54033874689482107470102149608232214733815981700541025879745712066325100574717235112151106097782425910328091516985561762583693174010209965669288073280797689 : Rat) / (5005 * 2 ^ 507)), ((-54033874687574837999865330533631811282658563620111215271104651776563507355944630348363453432161064427180201633907507102253335453910065077350283014320243719 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS005G011082F01AtanShifted : QI := ⟨((87572601269720604254745493995479572898394792413063358540205879398856841512923220116307696217644440123789754803181142717623080182661405545803473252031747538633714896854871 : Rat) / (477313995361328125 * 2 ^ 507)), ((17514520253980499129153709319146783334614464691562818263551069866475977644120349218609225244752453168152198168945892733808725185805574126971713594234819928339186605544277 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS005G011082F01AtanPositive : QI := ⟨((45314725021791248185226088390991558833705394287202173484191395212388543715972699969239640715804966947642823602966686189830134448145522051975508009439808283855596705361067 : Rat) / (95462799072265625 * 2 ^ 507)), ((226573625109138132318153453050849356574760655705408947229563836952524208846585230980243832660521407778622290507315049648773133749670884318378504661910983145889512526848169 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS005G011082F01AtanValue : QI := ⟨((622826688411 : Rat) / 549755813888), ((155706672103 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_9cea81f47aa04252 : q11EdgeS005G011082F01AtanSeries.lo = N3.frac (-54033874689482107470102149608232214733815981700541025879745712066325100574717235112151106097782425910328091516985561762583693174010209965669288073280797689) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G011082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a53f185df5be6be2 : q11EdgeS005G011082F01AtanSeries.hi = N3.frac (-54033874687574837999865330533631811282658563620111215271104651776563507355944630348363453432161064427180201633907507102253335453910065077350283014320243719) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G011082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082F01AtanSeries_exact : atser q11EdgeS005G011082F01AtanRatio = q11EdgeS005G011082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G011082F01AtanRatio q11EdgeS005G011082F01AtanDown q11EdgeS005G011082F01AtanUp q11EdgeS005G011082F01AtanH0 q11EdgeS005G011082F01AtanP6 q11EdgeS005G011082F01AtanSeries
    q11EdgeS005G011082F01AtanDown_exact q11EdgeS005G011082F01AtanUp_exact q11EdgeS005G011082F01AtanH0_exact q11EdgeS005G011082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G011082F01AtanDown = N3.frac (-14168379609) (549755813888) := by simp only [q11EdgeS005G011082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G011082F01AtanUp = N3.frac (-28336759217) (1099511627776) := by simp only [q11EdgeS005G011082F01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G011082F01AtanH0 = N3.frac (970650567785743415808232369723544100573446765195970994851316574235948231744608444994148349720125271901512413217069688013) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_4a045db6f0ce7b72
  have hBridge7 : q11EdgeS005G011082F01AtanP6 = N3.frac (65439837324755350337061224962038478639847966823468477163647175434302090943790228970603763275910431819299313714629395013281) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_6e168ef11f6d8909
  have hInt8 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-14168379609 : Int) * 1 < (0 : Int) * 549755813888 := by decide +kernel
  have hBridge11 : q11EdgeS005G011082F01AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-14168379609 : Int) * (970650567785743415808232369723544100573446765195970994851316574235948231744608444994148349720125271901512413217069688013 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (-13752545712079799293443367761524811201777068354849606332406837737208343681429916787744289602495623759334969131685112258375380926917 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G011082F01AtanDown * q11EdgeS005G011082F01AtanH0) = N3.frac (-13752545712079799293443367761524811201777068354849606332406837737208343681429916787744289602495623759334969131685112258375380926917) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G011082F01AtanDown) = N3.frac (14168379609) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-14168379609) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (14168379609 : Int) * (65439837324755350337061224962038478639847966823468477163647175434302090943790228970603763275910431819299313714629395013281 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (927176456768340816629269536736707779834203988001739274499700796493811464474061045320543420017072403098945169102049165298176804587129 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G011082F01AtanDown) * q11EdgeS005G011082F01AtanP6) = N3.frac (927176456768340816629269536736707779834203988001739274499700796493811464474061045320543420017072403098945169102049165298176804587129) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (927176456768340816629269536736707779834203988001739274499700796493811464474061045320543420017072403098945169102049165298176804587129 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (927176456768340816629269536736707779834203988001739274499700796493811464474061045320543420017072403098945169102049165298176804587129 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G011082F01AtanDown) * q11EdgeS005G011082F01AtanP6) / (13 : Rat)) = N3.frac (927176456768340816629269536736707779834203988001739274499700796493811464474061045320543420017072403098945169102049165298176804587129) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-13752545712079799293443367761524811201777068354849606332406837737208343681429916787744289602495623759334969131685112258375380926917 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (927176456768340816629269536736707779834203988001739274499700796493811464474061045320543420017072403098945169102049165298176804587129 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (-54033874689482107470102149608232214733815981700541025879745712066325100574717235112151106097782425910328091516985561762583693174010209965669288073280797689 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G011082F01AtanDown * q11EdgeS005G011082F01AtanH0) - (((-q11EdgeS005G011082F01AtanDown) * q11EdgeS005G011082F01AtanP6) / (13 : Rat))) = N3.frac (-54033874689482107470102149608232214733815981700541025879745712066325100574717235112151106097782425910328091516985561762583693174010209965669288073280797689) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-13752545712079799293443367761524811201777068354849606332406837737208343681429916787744289602495623759334969131685112258375380926917 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (927176456768340816629269536736707779834203988001739274499700796493811464474061045320543420017072403098945169102049165298176804587129 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (-54033874689482107469388223736520592305011444157253760889273374995563761333352465498850871270137398905431273083572416012197505393801632108389691933748708359 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G011082F01AtanDown * q11EdgeS005G011082F01AtanH0) + (((-q11EdgeS005G011082F01AtanDown) * q11EdgeS005G011082F01AtanP6) / (13 : Rat))) = N3.frac (-54033874689482107469388223736520592305011444157253760889273374995563761333352465498850871270137398905431273083572416012197505393801632108389691933748708359) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-28336759217 : Int) * 549755813888 - (-14168379609 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge44 : (q11EdgeS005G011082F01AtanUp - q11EdgeS005G011082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-54033874689482107469388223736520592305011444157253760889273374995563761333352465498850871270137398905431273083572416012197505393801632108389691933748708359 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (-54033874687574837999865330533631811282658563620111215271104651776563507355944630348363453432161064427180201633907507102253335453910065077350283014320243719 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G011082F01AtanDown * q11EdgeS005G011082F01AtanH0) + (((-q11EdgeS005G011082F01AtanDown) * q11EdgeS005G011082F01AtanP6) / (13 : Rat))) + (q11EdgeS005G011082F01AtanUp - q11EdgeS005G011082F01AtanDown)) = N3.frac (-54033874687574837999865330533631811282658563620111215271104651776563507355944630348363453432161064427180201633907507102253335453910065077350283014320243719) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G011082F01AtanSeries.lo = N3.frac (-54033874689482107470102149608232214733815981700541025879745712066325100574717235112151106097782425910328091516985561762583693174010209965669288073280797689) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9cea81f47aa04252
  have hBridge53 : q11EdgeS005G011082F01AtanSeries.hi = N3.frac (-54033874687574837999865330533631811282658563620111215271104651776563507355944630348363453432161064427180201633907507102253335453910065077350283014320243719) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a53f185df5be6be2
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-54033874689482107470102149608232214733815981700541025879745712066325100574717235112151106097782425910328091516985561762583693174010209965669288073280797689 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (-54033874689482107470102149608232214733815981700541025879745712066325100574717235112151106097782425910328091516985561762583693174010209965669288073280797689 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G011082F01AtanDown * q11EdgeS005G011082F01AtanH0) - (((-q11EdgeS005G011082F01AtanDown) * q11EdgeS005G011082F01AtanP6) / (13 : Rat))) = q11EdgeS005G011082F01AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-54033874687574837999865330533631811282658563620111215271104651776563507355944630348363453432161064427180201633907507102253335453910065077350283014320243719 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (-54033874687574837999865330533631811282658563620111215271104651776563507355944630348363453432161064427180201633907507102253335453910065077350283014320243719 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G011082F01AtanDown * q11EdgeS005G011082F01AtanH0) + (((-q11EdgeS005G011082F01AtanDown) * q11EdgeS005G011082F01AtanP6) / (13 : Rat))) + (q11EdgeS005G011082F01AtanUp - q11EdgeS005G011082F01AtanDown)) = q11EdgeS005G011082F01AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_affe083797edafb8 : q11EdgeS005G011082F01AtanShifted.lo = N3.frac (87572601269720604254745493995479572898394792413063358540205879398856841512923220116307696217644440123789754803181142717623080182661405545803473252031747538633714896854871) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G011082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d6a40706298e7fb0 : q11EdgeS005G011082F01AtanShifted.hi = N3.frac (17514520253980499129153709319146783334614464691562818263551069866475977644120349218609225244752453168152198168945892733808725185805574126971713594234819928339186605544277) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G011082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082F01AtanShifted_exact : atanS q11EdgeS005G011082F01AtanReduced = q11EdgeS005G011082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G011082F01AtanReduced q11EdgeS005G011082F01AtanRatio q11EdgeS005G011082F01AtanIndex q11EdgeS005G011082F01AtanSeries q11EdgeS005G011082F01AtanShifted
    q11EdgeS005G011082F01AtanIndex_exact q11EdgeS005G011082F01AtanRatio_exact q11EdgeS005G011082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G011082F01AtanSeries.lo = N3.frac (-54033874689482107470102149608232214733815981700541025879745712066325100574717235112151106097782425910328091516985561762583693174010209965669288073280797689) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9cea81f47aa04252
  have hBridge9 : q11EdgeS005G011082F01AtanSeries.hi = N3.frac (-54033874687574837999865330533631811282658563620111215271104651776563507355944630348363453432161064427180201633907507102253335453910065077350283014320243719) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a53f185df5be6be2
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((463647609000806116214 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (-54033874689482107470102149608232214733815981700541025879745712066325100574717235112151106097782425910328091516985561762583693174010209965669288073280797689 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (87572601269720604254745493995479572898394792413063358540205879398856841512923220116307696217644440123789754803181142717623080182661405545803473252031747538633714896854871 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G011082F01AtanSeries.lo) = N3.frac (87572601269720604254745493995479572898394792413063358540205879398856841512923220116307696217644440123789754803181142717623080182661405545803473252031747538633714896854871) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt18 : ((463647609000806116215 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (-54033874687574837999865330533631811282658563620111215271104651776563507355944630348363453432161064427180201633907507102253335453910065077350283014320243719 : Int) * 1000000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (17514520253980499129153709319146783334614464691562818263551069866475977644120349218609225244752453168152198168945892733808725185805574126971713594234819928339186605544277 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G011082F01AtanSeries.hi) = N3.frac (17514520253980499129153709319146783334614464691562818263551069866475977644120349218609225244752453168152198168945892733808725185805574126971713594234819928339186605544277) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G011082F01AtanShifted.lo = N3.frac (87572601269720604254745493995479572898394792413063358540205879398856841512923220116307696217644440123789754803181142717623080182661405545803473252031747538633714896854871) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_affe083797edafb8
  have hBridge21 : q11EdgeS005G011082F01AtanShifted.hi = N3.frac (17514520253980499129153709319146783334614464691562818263551069866475977644120349218609225244752453168152198168945892733808725185805574126971713594234819928339186605544277) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d6a40706298e7fb0
  have hInt22 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (87572601269720604254745493995479572898394792413063358540205879398856841512923220116307696217644440123789754803181142717623080182661405545803473252031747538633714896854871 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (87572601269720604254745493995479572898394792413063358540205879398856841512923220116307696217644440123789754803181142717623080182661405545803473252031747538633714896854871 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G011082F01AtanSeries.lo) = q11EdgeS005G011082F01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt27 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt28 : (17514520253980499129153709319146783334614464691562818263551069866475977644120349218609225244752453168152198168945892733808725185805574126971713594234819928339186605544277 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (17514520253980499129153709319146783334614464691562818263551069866475977644120349218609225244752453168152198168945892733808725185805574126971713594234819928339186605544277 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G011082F01AtanSeries.hi) = q11EdgeS005G011082F01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G011082F01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_3a929e678e396698 : q11EdgeS005G011082F01AtanPositive.lo = N3.frac (45314725021791248185226088390991558833705394287202173484191395212388543715972699969239640715804966947642823602966686189830134448145522051975508009439808283855596705361067) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G011082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5e58053e6811d685 : q11EdgeS005G011082F01AtanPositive.hi = N3.frac (226573625109138132318153453050849356574760655705408947229563836952524208846585230980243832660521407778622290507315049648773133749670884318378504661910983145889512526848169) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G011082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082F01AtanPositive_exact : atanP q11EdgeS005G011082F01AtanMagnitude = q11EdgeS005G011082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G011082F01AtanMagnitude q11EdgeS005G011082F01AtanReduced q11EdgeS005G011082F01AtanShifted q11EdgeS005G011082F01AtanPositive
    q11EdgeS005G011082F01AtanReduced_exact q11EdgeS005G011082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G011082F01AtanMagnitude = N3.frac (1816532455319105637349) (850490831612500000000) := by simp only [q11EdgeS005G011082F01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (850490831612500000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 850490831612500000000 < (1816532455319105637349 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G011082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G011082F01AtanShifted.lo = N3.frac (87572601269720604254745493995479572898394792413063358540205879398856841512923220116307696217644440123789754803181142717623080182661405545803473252031747538633714896854871) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_affe083797edafb8
  have hBridge24 : q11EdgeS005G011082F01AtanShifted.hi = N3.frac (17514520253980499129153709319146783334614464691562818263551069866475977644120349218609225244752453168152198168945892733808725185805574126971713594234819928339186605544277) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d6a40706298e7fb0
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt32 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) - (17514520253980499129153709319146783334614464691562818263551069866475977644120349218609225244752453168152198168945892733808725185805574126971713594234819928339186605544277 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (45314725021791248185226088390991558833705394287202173484191395212388543715972699969239640715804966947642823602966686189830134448145522051975508009439808283855596705361067 : Int) * 100000000000000000000 * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G011082F01AtanShifted.hi) = N3.frac (45314725021791248185226088390991558833705394287202173484191395212388543715972699969239640715804966947642823602966686189830134448145522051975508009439808283855596705361067) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (87572601269720604254745493995479572898394792413063358540205879398856841512923220116307696217644440123789754803181142717623080182661405545803473252031747538633714896854871 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (226573625109138132318153453050849356574760655705408947229563836952524208846585230980243832660521407778622290507315049648773133749670884318378504661910983145889512526848169 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G011082F01AtanShifted.lo) = N3.frac (226573625109138132318153453050849356574760655705408947229563836952524208846585230980243832660521407778622290507315049648773133749670884318378504661910983145889512526848169) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G011082F01AtanPositive.lo = N3.frac (45314725021791248185226088390991558833705394287202173484191395212388543715972699969239640715804966947642823602966686189830134448145522051975508009439808283855596705361067) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3a929e678e396698
  have hBridge46 : q11EdgeS005G011082F01AtanPositive.hi = N3.frac (226573625109138132318153453050849356574760655705408947229563836952524208846585230980243832660521407778622290507315049648773133749670884318378504661910983145889512526848169) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5e58053e6811d685
  have hInt47 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (45314725021791248185226088390991558833705394287202173484191395212388543715972699969239640715804966947642823602966686189830134448145522051975508009439808283855596705361067 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (45314725021791248185226088390991558833705394287202173484191395212388543715972699969239640715804966947642823602966686189830134448145522051975508009439808283855596705361067 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G011082F01AtanShifted.hi) = q11EdgeS005G011082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (226573625109138132318153453050849356574760655705408947229563836952524208846585230980243832660521407778622290507315049648773133749670884318378504661910983145889512526848169 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (226573625109138132318153453050849356574760655705408947229563836952524208846585230980243832660521407778622290507315049648773133749670884318378504661910983145889512526848169 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G011082F01AtanShifted.lo) = q11EdgeS005G011082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G011082F01AtanValue_exact : atanI q11EdgeS005G011082F01AtanArgument = q11EdgeS005G011082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G011082F01AtanArgument q11EdgeS005G011082F01AtanMagnitude q11EdgeS005G011082F01AtanPositive q11EdgeS005G011082F01AtanValue
    q11EdgeS005G011082F01AtanMagnitude_exact q11EdgeS005G011082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G011082F01AtanArgument = N3.frac (1816532455319105637349) (850490831612500000000) := by simp only [q11EdgeS005G011082F01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (850490831612500000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 850490831612500000000 ≤ (1816532455319105637349 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G011082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G011082F01AtanPositive.lo = N3.frac (45314725021791248185226088390991558833705394287202173484191395212388543715972699969239640715804966947642823602966686189830134448145522051975508009439808283855596705361067) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3a929e678e396698
  have hBridge10 : q11EdgeS005G011082F01AtanPositive.hi = N3.frac (226573625109138132318153453050849356574760655705408947229563836952524208846585230980243832660521407778622290507315049648773133749670884318378504661910983145889512526848169) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5e58053e6811d685
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1245653376822 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) ≤ (45314725021791248185226088390991558833705394287202173484191395212388543715972699969239640715804966947642823602966686189830134448145522051975508009439808283855596705361067 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 37590640936097881583898014309683968717688399221848769352331475877970272295777969752826877625237212207081917862084161716141949214060199123253911305234594839329442986196992 rfl
  have hInt13 : (45314725021791248185226088390991558833705394287202173484191395212388543715972699969239640715804966947642823602966686189830134448145522051975508009439808283855596705361067 : Int) * 1099511627776 < ((1245653376822 : Int)+1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2407698889390863678348114676209912524607239060488973009396730414317690719371923184650580412094697720994712640988197061692846608723385818718523461818205160670557013803007 rfl
  have hBridge14 : (rdn q11EdgeS005G011082F01AtanPositive.lo) = N3.frac (1245653376822) 1099511627776 := root129_rdn_cert (1245653376822 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1245653376824 : Int)-1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) < (226573625109138132318153453050849356574760655705408947229563836952524208846585230980243832660521407778622290507315049648773133749670884318378504661910983145889512526848169 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 187953206074709153300900833880835997864491838787643287597863738267522548830268467730967883764393672056878134976312065041660208665652524894511107863207201841973199995142143 rfl
  have hInt17 : (226573625109138132318153453050849356574760655705408947229563836952524208846585230980243832660521407778622290507315049648773133749670884318378504661910983145889512526848169 : Int) * 1099511627776 ≤ (1245653376824 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 12038493052734573010329811048633408346986352624045424210777293193917266245480996956419406422265877583505017539049728847513770448265399815351065972056798158026800004857856 rfl
  have hBridge18 : (rup q11EdgeS005G011082F01AtanPositive.hi) = N3.frac (1245653376824) 1099511627776 := root129_rup_cert (1245653376824 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G011082F01AtanValue.lo = N3.frac (622826688411) (549755813888) := by simp only [q11EdgeS005G011082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G011082F01AtanValue.hi = N3.frac (155706672103) (137438953472) := by simp only [q11EdgeS005G011082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1245653376822 : Int) * 549755813888 = (622826688411 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G011082F01AtanPositive.lo) = q11EdgeS005G011082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1245653376824 : Int) * 137438953472 = (155706672103 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G011082F01AtanPositive.hi) = q11EdgeS005G011082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G011082F01 : EV := ⟨⟨((337107658913 : Rat) / 274877906944), ((674215317829 : Rat) / 549755813888)⟩, ⟨((2151840872273 : Rat) / 2199023255552), ((2151840872275 : Rat) / 2199023255552)⟩, ⟨((622826688411 : Rat) / 549755813888), ((155706672103 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS005G011082F01AtU_exact : edge q11EdgeS005G011082F01U q11EdgeS005G011082Y = q11EdgeS005G011082F01 := by
  refine q11Edge082_exact q11EdgeS005G011082F01U q11EdgeS005G011082Y q11EdgeS005G011082F01LogArgument q11EdgeS005G011082F01AtanArgument q11EdgeS005G011082F01LogValue q11EdgeS005G011082F01AtanValue q11EdgeS005G011082F01
    q11EdgeS005G011082F01LogArgument_exact q11EdgeS005G011082F01AtanArgument_exact q11EdgeS005G011082F01LogValue_exact q11EdgeS005G011082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G011082F01U = N3.frac (1816532455319105637349) (753885727751597005000) := by simp only [q11EdgeS005G011082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 753885727751597005000 ≤ (1816532455319105637349 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G011082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (150777145550319401 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 150777145550319401 ≤ (170098166322500000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G011082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G011082F01LogValue.lo = N3.frac (2151840872273) (1099511627776) := by simp only [q11EdgeS005G011082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G011082F01LogValue.hi = N3.frac (2151840872275) (1099511627776) := by simp only [q11EdgeS005G011082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (2151840872273 : Int) * (2199023255552 : Int) = (2151840872273 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082F01LogValue.lo) = N3.frac (2151840872273) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (2151840872275 : Int) * (2199023255552 : Int) = (2151840872275 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082F01LogValue.hi) = N3.frac (2151840872275) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G011082F01AtanValue.lo = N3.frac (622826688411) (549755813888) := by simp only [q11EdgeS005G011082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G011082F01AtanValue.hi = N3.frac (155706672103) (137438953472) := by simp only [q11EdgeS005G011082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((2151840872273 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-47182383279 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082F01LogValue.lo) - (1 : Rat)) = N3.frac (-47182383279) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (753885727751597005000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1657812247354505599102232821760000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (1816532455319105637349 : Int) * (-47182383279 : Int) * (1657812247354505599102232821760000 : Int) = (-85708330545608984432890095487371 : Int) * 753885727751597005000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G011082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082F01LogValue.lo) - (1 : Rat))) = N3.frac (-85708330545608984432890095487371) (1657812247354505599102232821760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (150777145550319401 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (2590331636491414998597238784 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (170098166322500000 : Int) * (622826688411 : Int) * (2590331636491414998597238784 : Int) = (3310677426107067538704609375 : Int) * 150777145550319401 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G011082Y * q11EdgeS005G011082F01AtanValue.lo) = N3.frac (3310677426107067538704609375) (2590331636491414998597238784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1657812247354505599102232821760000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2590331636491414998597238784 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (1657812247354505599102232821760000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-85708330545608984432890095487371 : Int) * 2590331636491414998597238784 + (3310677426107067538704609375 : Int) * 1657812247354505599102232821760000) * (1657812247354505599102232821760000 : Int) = (2033125222162914240338059904512629 : Int) * 1657812247354505599102232821760000 * 2590331636491414998597238784 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G011082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G011082Y * q11EdgeS005G011082F01AtanValue.lo)) = N3.frac (2033125222162914240338059904512629) (1657812247354505599102232821760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((2151840872275 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-47182383277 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082F01LogValue.hi) - (1 : Rat)) = N3.frac (-47182383277) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (753885727751597005000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (1657812247354505599102232821760000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (1816532455319105637349 : Int) * (-47182383277 : Int) * (1657812247354505599102232821760000 : Int) = (-85708330541975919522251884212673 : Int) * 753885727751597005000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G011082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082F01LogValue.hi) - (1 : Rat))) = N3.frac (-85708330541975919522251884212673) (1657812247354505599102232821760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (150777145550319401 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (647582909122853749649309696 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (170098166322500000 : Int) * (155706672103 : Int) * (647582909122853749649309696 : Int) = (827669356528095776600546875 : Int) * 150777145550319401 * 137438953472 := by decide +kernel
  have hBridge72 : (q11EdgeS005G011082Y * q11EdgeS005G011082F01AtanValue.hi) = N3.frac (827669356528095776600546875) (647582909122853749649309696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1657812247354505599102232821760000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (647582909122853749649309696 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1657812247354505599102232821760000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-85708330541975919522251884212673 : Int) * 647582909122853749649309696 + (827669356528095776600546875 : Int) * 1657812247354505599102232821760000) * (1657812247354505599102232821760000 : Int) = (2033125222169949268575148115787327 : Int) * 1657812247354505599102232821760000 * 647582909122853749649309696 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G011082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G011082Y * q11EdgeS005G011082F01AtanValue.hi)) = N3.frac (2033125222169949268575148115787327) (1657812247354505599102232821760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1657812247354505599102232821760000 : Nat) := by decide +kernel
  have hInt79 : (1348430635652 : Int) * 1657812247354505599102232821760000 ≤ (2033125222162914240338059904512629 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (2033125222162914240338059904512629 : Int) * 1099511627776 < ((1348430635652 : Int)+1) * 1657812247354505599102232821760000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G011082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G011082Y * q11EdgeS005G011082F01AtanValue.lo))) = N3.frac (1348430635652) 1099511627776 := root129_rdn_cert (1348430635652 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1657812247354505599102232821760000 : Nat) := by decide +kernel
  have hInt83 : ((1348430635658 : Int)-1) * 1657812247354505599102232821760000 < (2033125222169949268575148115787327 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (2033125222169949268575148115787327 : Int) * 1099511627776 ≤ (1348430635658 : Int) * 1657812247354505599102232821760000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G011082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G011082Y * q11EdgeS005G011082F01AtanValue.hi))) = N3.frac (1348430635658) 1099511627776 := root129_rup_cert (1348430635658 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G011082F01.g.lo = N3.frac (337107658913) (274877906944) := by simp only [q11EdgeS005G011082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1348430635652 : Int) * 274877906944 = (337107658913 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G011082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G011082Y * q11EdgeS005G011082F01AtanValue.lo))) = q11EdgeS005G011082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G011082F01.g.hi = N3.frac (674215317829) (549755813888) := by simp only [q11EdgeS005G011082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (1348430635658 : Int) * 549755813888 = (674215317829 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G011082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G011082Y * q11EdgeS005G011082F01AtanValue.hi))) = q11EdgeS005G011082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G011082F01.l.lo = N3.frac (2151840872273) (2199023255552) := by simp only [q11EdgeS005G011082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (2151840872273 : Int) * 2199023255552 = (2151840872273 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082F01LogValue.lo) = q11EdgeS005G011082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G011082F01.l.hi = N3.frac (2151840872275) (2199023255552) := by simp only [q11EdgeS005G011082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (2151840872275 : Int) * 2199023255552 = (2151840872275 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082F01LogValue.hi) = q11EdgeS005G011082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G011082F01.a.lo = N3.frac (622826688411) (549755813888) := by simp only [q11EdgeS005G011082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (622826688411 : Int) * 549755813888 = (622826688411 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G011082F01AtanValue.lo = q11EdgeS005G011082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G011082F01.a.hi = N3.frac (155706672103) (137438953472) := by simp only [q11EdgeS005G011082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (155706672103 : Int) * 137438953472 = (155706672103 : Int) * 137438953472 := by decide +kernel
  have hBridge115 : q11EdgeS005G011082F01AtanValue.hi = q11EdgeS005G011082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G011082F01_exact : edge (q11EdgeS005G011082X + frequencyEdge 1) q11EdgeS005G011082Y = q11EdgeS005G011082F01 := by
  rw [q11EdgeS005G011082F01U_exact]
  exact q11EdgeS005G011082F01AtU_exact

end Li2Lean.P0.Q11Data
end
