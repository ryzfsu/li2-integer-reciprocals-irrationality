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

def q11EdgeS005G011082F02U : Rat := ((2570418183070702642349 : Rat) / 753885727751597005000)
def q11EdgeS005G011082F02LogArgument : Rat := ((7330384290517414033315185977369130608237801 : Rat) / 568343690507555038615793327924970025000000)
def q11EdgeS005G011082F02AtanArgument : Rat := ((2570418183070702642349 : Rat) / 850490831612500000000)
theorem q11EdgeS005G011082F02U_exact : q11EdgeS005G011082X + frequencyEdge 2 = q11EdgeS005G011082F02U := by
  have hBridge1 : q11EdgeS005G011082X = N3.frac (685703863691710129849) (753885727751597005000) := by simp only [q11EdgeS005G011082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (753885727751597005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (753885727751597005000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((685703863691710129849 : Int) * 2 + (5 : Int) * 753885727751597005000) * (753885727751597005000 : Int) = (2570418183070702642349 : Int) * 753885727751597005000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G011082X + frequencyEdge 2) = N3.frac (2570418183070702642349) (753885727751597005000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G011082F02U = N3.frac (2570418183070702642349) (753885727751597005000) := by simp only [q11EdgeS005G011082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (753885727751597005000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (753885727751597005000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (2570418183070702642349 : Int) * 753885727751597005000 = (2570418183070702642349 : Int) * 753885727751597005000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G011082X + frequencyEdge 2) = q11EdgeS005G011082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G011082F02LogArgument_exact : q11EdgeS005G011082F02U ^ 2 + q11EdgeS005G011082Y ^ 2 = q11EdgeS005G011082F02LogArgument := by
  have hBridge1 : q11EdgeS005G011082F02U = N3.frac (2570418183070702642349) (753885727751597005000) := by simp only [q11EdgeS005G011082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (753885727751597005000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (753885727751597005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (568343690507555038615793327924970025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2570418183070702642349 : Int) * (2570418183070702642349 : Int) * (568343690507555038615793327924970025000000 : Int) = (6607049635860492203965029727369130608237801 : Int) * 753885727751597005000 * 753885727751597005000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G011082F02U * q11EdgeS005G011082F02U) = N3.frac (6607049635860492203965029727369130608237801) (568343690507555038615793327924970025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082F02U ^ 2) = (q11EdgeS005G011082F02U * q11EdgeS005G011082F02U) := pow_two q11EdgeS005G011082F02U
  have hBridge8 : (q11EdgeS005G011082F02U ^ 2) = N3.frac (6607049635860492203965029727369130608237801) (568343690507555038615793327924970025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((6607049635860492203965029727369130608237801 : Int) * 22733747620302201544631733116998801 + (28933386186276873174006250000000000 : Int) * 568343690507555038615793327924970025000000) * (568343690507555038615793327924970025000000 : Int) = (7330384290517414033315185977369130608237801 : Int) * 568343690507555038615793327924970025000000 * 22733747620302201544631733116998801 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G011082F02U ^ 2) + (q11EdgeS005G011082Y ^ 2)) = N3.frac (7330384290517414033315185977369130608237801) (568343690507555038615793327924970025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G011082F02LogArgument = N3.frac (7330384290517414033315185977369130608237801) (568343690507555038615793327924970025000000) := by simp only [q11EdgeS005G011082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (568343690507555038615793327924970025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (568343690507555038615793327924970025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (7330384290517414033315185977369130608237801 : Int) * 568343690507555038615793327924970025000000 = (7330384290517414033315185977369130608237801 : Int) * 568343690507555038615793327924970025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G011082F02U ^ 2) + (q11EdgeS005G011082Y ^ 2)) = q11EdgeS005G011082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G011082F02AtanArgument_exact : q11EdgeS005G011082F02U / q11EdgeS005G011082Y = q11EdgeS005G011082F02AtanArgument := by
  have hBridge1 : q11EdgeS005G011082F02U = N3.frac (2570418183070702642349) (753885727751597005000) := by simp only [q11EdgeS005G011082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G011082Y = N3.frac (170098166322500000) (150777145550319401) := by simp only [q11EdgeS005G011082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (753885727751597005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (150777145550319401 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (850490831612500000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (170098166322500000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (2570418183070702642349 : Int) * 150777145550319401 * (850490831612500000000 : Int) = (2570418183070702642349 : Int) * 753885727751597005000 * (170098166322500000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G011082F02U / q11EdgeS005G011082Y) = N3.frac (2570418183070702642349) (850490831612500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G011082F02AtanArgument = N3.frac (2570418183070702642349) (850490831612500000000) := by simp only [q11EdgeS005G011082F02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (850490831612500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (850490831612500000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2570418183070702642349 : Int) * 850490831612500000000 = (2570418183070702642349 : Int) * 850490831612500000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G011082F02U / q11EdgeS005G011082Y) = q11EdgeS005G011082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G011082F02LogK : Int := 4
def q11EdgeS005G011082F02LogDown : Rat := ((886330192683 : Rat) / 1099511627776)
def q11EdgeS005G011082F02LogUp : Rat := ((221582548171 : Rat) / 274877906944)
def q11EdgeS005G011082F02LogY : Rat := ((-213181435093 : Rat) / 1985841820459)
theorem q11EdgeS005G011082F02LogK_exact : logRed q11EdgeS005G011082F02LogArgument = q11EdgeS005G011082F02LogK := by
  have hBridge1 : q11EdgeS005G011082F02LogArgument = N3.frac (7330384290517414033315185977369130608237801) (568343690507555038615793327924970025000000) := by simp only [q11EdgeS005G011082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (568343690507555038615793327924970025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (3885789796461634235304246276605938602201 : Int) * 7330384290517414033315185977369130608237801 + (-50118146741098692329763134543316865302950 : Int) * 568343690507555038615793327924970025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G011082F02LogArgument.num = (7330384290517414033315185977369130608237801 : Int) ∧ q11EdgeS005G011082F02LogArgument.den = (568343690507555038615793327924970025000000 : Nat) := N3.canonical hInt2 (3885789796461634235304246276605938602201) (-50118146741098692329763134543316865302950) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 7330384290517414033315185977369130608237801 := by decide +kernel
  have hInt6 : (7330384290517414033315185977369130608237801 : Nat) < 2 ^ (142 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 7330384290517414033315185977369130608237801 = 142 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 568343690507555038615793327924970025000000 := by decide +kernel
  have hInt9 : (568343690507555038615793327924970025000000 : Nat) < 2 ^ (138 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 568343690507555038615793327924970025000000 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (568343690507555038615793327924970025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (9093499048120880617852693246799520400000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (7330384290517414033315185977369130608237801 : Int) * 1 * (9093499048120880617852693246799520400000000 : Int) = (7330384290517414033315185977369130608237801 : Int) * 568343690507555038615793327924970025000000 * (16 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G011082F02LogArgument / pow2z (4 : Int)) = N3.frac (7330384290517414033315185977369130608237801) (9093499048120880617852693246799520400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (9093499048120880617852693246799520400000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (7330384290517414033315185977369130608237801 : Int) * 3 ≤ (4 : Int) * 9093499048120880617852693246799520400000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G011082F02LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (9093499048120880617852693246799520400000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 9093499048120880617852693246799520400000000 ≤ (7330384290517414033315185977369130608237801 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G011082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (142 : Int) - 138 = 4 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G011082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G011082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 7330384290517414033315185977369130608237801 : Int) - (Nat.log2 568343690507555038615793327924970025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G011082F02LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS005G011082F02LogDown_exact : rdn (q11EdgeS005G011082F02LogArgument / pow2z q11EdgeS005G011082F02LogK) = q11EdgeS005G011082F02LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G011082F02LogK = pow2z (4 : Int) := by simp only [q11EdgeS005G011082F02LogK]
  have hBridge8 : pow2z q11EdgeS005G011082F02LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082F02LogArgument = N3.frac (7330384290517414033315185977369130608237801) (568343690507555038615793327924970025000000) := by simp only [q11EdgeS005G011082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (568343690507555038615793327924970025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (9093499048120880617852693246799520400000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7330384290517414033315185977369130608237801 : Int) * 1 * (9093499048120880617852693246799520400000000 : Int) = (7330384290517414033315185977369130608237801 : Int) * 568343690507555038615793327924970025000000 * (16 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G011082F02LogArgument / pow2z q11EdgeS005G011082F02LogK) = N3.frac (7330384290517414033315185977369130608237801) (9093499048120880617852693246799520400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (9093499048120880617852693246799520400000000 : Nat) := by decide +kernel
  have hInt17 : (886330192683 : Int) * 9093499048120880617852693246799520400000000 ≤ (7330384290517414033315185977369130608237801 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (7330384290517414033315185977369130608237801 : Int) * 1099511627776 < ((886330192683 : Int)+1) * 9093499048120880617852693246799520400000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G011082F02LogArgument / pow2z q11EdgeS005G011082F02LogK)) = N3.frac (886330192683) 1099511627776 := root129_rdn_cert (886330192683 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G011082F02LogDown = N3.frac (886330192683) (1099511627776) := by simp only [q11EdgeS005G011082F02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (886330192683 : Int) * 1099511627776 = (886330192683 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G011082F02LogArgument / pow2z q11EdgeS005G011082F02LogK)) = q11EdgeS005G011082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G011082F02LogUp_exact : rup (q11EdgeS005G011082F02LogArgument / pow2z q11EdgeS005G011082F02LogK) = q11EdgeS005G011082F02LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G011082F02LogK = pow2z (4 : Int) := by simp only [q11EdgeS005G011082F02LogK]
  have hBridge8 : pow2z q11EdgeS005G011082F02LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082F02LogArgument = N3.frac (7330384290517414033315185977369130608237801) (568343690507555038615793327924970025000000) := by simp only [q11EdgeS005G011082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (568343690507555038615793327924970025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (9093499048120880617852693246799520400000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7330384290517414033315185977369130608237801 : Int) * 1 * (9093499048120880617852693246799520400000000 : Int) = (7330384290517414033315185977369130608237801 : Int) * 568343690507555038615793327924970025000000 * (16 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G011082F02LogArgument / pow2z q11EdgeS005G011082F02LogK) = N3.frac (7330384290517414033315185977369130608237801) (9093499048120880617852693246799520400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (9093499048120880617852693246799520400000000 : Nat) := by decide +kernel
  have hInt17 : ((886330192684 : Int)-1) * 9093499048120880617852693246799520400000000 < (7330384290517414033315185977369130608237801 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (7330384290517414033315185977369130608237801 : Int) * 1099511627776 ≤ (886330192684 : Int) * 9093499048120880617852693246799520400000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G011082F02LogArgument / pow2z q11EdgeS005G011082F02LogK)) = N3.frac (886330192684) 1099511627776 := root129_rup_cert (886330192684 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G011082F02LogUp = N3.frac (221582548171) (274877906944) := by simp only [q11EdgeS005G011082F02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (886330192684 : Int) * 274877906944 = (221582548171 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G011082F02LogArgument / pow2z q11EdgeS005G011082F02LogK)) = q11EdgeS005G011082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G011082F02LogY_exact : logCoordinate q11EdgeS005G011082F02LogDown = q11EdgeS005G011082F02LogY := by
  have hBridge1 : q11EdgeS005G011082F02LogDown = N3.frac (886330192683) (1099511627776) := by simp only [q11EdgeS005G011082F02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((886330192683 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-213181435093 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G011082F02LogDown - (1 : Rat)) = N3.frac (-213181435093) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((886330192683 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1985841820459 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G011082F02LogDown + (1 : Rat)) = N3.frac (1985841820459) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1985841820459 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1985841820459 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-213181435093 : Int) * 1099511627776 * (1985841820459 : Int) = (-213181435093 : Int) * 1099511627776 * (1985841820459 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G011082F02LogDown - (1 : Rat)) / (q11EdgeS005G011082F02LogDown + (1 : Rat))) = N3.frac (-213181435093) (1985841820459) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G011082F02LogDown = ((q11EdgeS005G011082F02LogDown - (1 : Rat)) / (q11EdgeS005G011082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G011082F02LogDown = N3.frac (-213181435093) (1985841820459) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G011082F02LogY = N3.frac (-213181435093) (1985841820459) := by simp only [q11EdgeS005G011082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1985841820459 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1985841820459 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-213181435093 : Int) * 1985841820459 = (-213181435093 : Int) * 1985841820459 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G011082F02LogDown = q11EdgeS005G011082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G011082F02LogH0 : Rat := ((43085954843036132086873113323057154879094726906467661367413471678727243489483515672299526022539565863371731192115637842529724 : Rat) / 42919933238817408612593756307765539034932228503483692029247727685247146258106452720957352200322712902024715688909716262883045)
def q11EdgeS005G011082F02LogH1 : Rat := ((3653136021266472462378329793311809924811236437832213276534405110431694915846613666765204584591587471 : Rat) / 10883528853396832076401136968580873932517836987845497138407057401870329687537428088306988932220530445)
def q11EdgeS005G011082F02LogH2 : Rat := ((556548203653767775277713846630337746671507003658873727719021742807712894944 : Rat) / 2759817906603647345350153841144245510128599000640163279027654066379864905845)
def q11EdgeS005G011082F02LogH3 : Rat := ((20175987417469066323979415087056791957030840023995 : Rat) / 139965538387541301728621891189854249158279014433849)
def q11EdgeS005G011082F02LogH4 : Rat := ((3980751092103442349813212 : Rat) / 35492109622955236718736129)
def q11EdgeS005G011082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G011082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G011082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G011082F02LogP1 : Rat := ((45446324268310971918649 : Rat) / 3943567735883915190970681)
def q11EdgeS005G011082F02LogP2 : Rat := ((2065368389500470797130425844482052240273985201 : Rat) / 15551726487504589080957987909983805462031001603761)
def q11EdgeS005G011082F02LogP3 : Rat := ((93863401562757593955853733367731527585960380484082207795396401913449 : Rat) / 61329286813414385452225640914316566891746644458670295089503423697330331241)
def q11EdgeS005G011082F02LogP4 : Rat := ((4265746584347768449272097917384085411508715841078392598633375378521037247812868370367010401 : Rat) / 241856196742151823920025265968463865167063044174344380853490164486007326389720624184599754049345121)
def q11EdgeS005G011082F02LogP5 : Rat := ((193862502518708625627604314385016351630863645353391940916589838615248202740595613319861839009619826628693108868249 : Rat) / 953776294195942413613194584617011978554049522299637600649949504116603250180143393799052271118282508933882570864660361397401)
def q11EdgeS005G011082F02LogP6 : Rat := ((8810338152931484731243060099866472082120238588986689308593685531969283900841675533306373098505104948985947290138265980746896028487075601 : Rat) / 3761281421042043625470533796956752826491448202579518257243672644878465020464673204102349151605777150528214608680060747058204891856266754682780600081)
theorem q11EdgeS005G011082F02LogH6_exact : hsum (q11EdgeS005G011082F02LogY ^ 2) 6 0 = q11EdgeS005G011082F02LogH6 := by
  have hBridge1 : q11EdgeS005G011082F02LogY = N3.frac (-213181435093) (1985841820459) := by simp only [q11EdgeS005G011082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1985841820459 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1985841820459 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3943567735883915190970681 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-213181435093 : Int) * (-213181435093 : Int) * (3943567735883915190970681 : Int) = (45446324268310971918649 : Int) * 1985841820459 * 1985841820459 := by decide +kernel
  have hBridge6 : (q11EdgeS005G011082F02LogY * q11EdgeS005G011082F02LogY) = N3.frac (45446324268310971918649) (3943567735883915190970681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082F02LogY ^ 2) = (q11EdgeS005G011082F02LogY * q11EdgeS005G011082F02LogY) := pow_two q11EdgeS005G011082F02LogY
  have hBridge8 : (q11EdgeS005G011082F02LogY ^ 2) = N3.frac (45446324268310971918649) (3943567735883915190970681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082F02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G011082F02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G011082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G011082F02LogH5_exact : hsum (q11EdgeS005G011082F02LogY ^ 2) 5 1 = q11EdgeS005G011082F02LogH5 := by
  have hBridge1 : q11EdgeS005G011082F02LogY = N3.frac (-213181435093) (1985841820459) := by simp only [q11EdgeS005G011082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1985841820459 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1985841820459 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3943567735883915190970681 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-213181435093 : Int) * (-213181435093 : Int) * (3943567735883915190970681 : Int) = (45446324268310971918649 : Int) * 1985841820459 * 1985841820459 := by decide +kernel
  have hBridge6 : (q11EdgeS005G011082F02LogY * q11EdgeS005G011082F02LogY) = N3.frac (45446324268310971918649) (3943567735883915190970681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082F02LogY ^ 2) = (q11EdgeS005G011082F02LogY * q11EdgeS005G011082F02LogY) := pow_two q11EdgeS005G011082F02LogY
  have hBridge8 : (q11EdgeS005G011082F02LogY ^ 2) = N3.frac (45446324268310971918649) (3943567735883915190970681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082F02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G011082F02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G011082F02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G011082F02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3943567735883915190970681 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (45446324268310971918649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3943567735883915190970681 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G011082F02LogY ^ 2) * q11EdgeS005G011082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G011082F02LogY ^ 2) * q11EdgeS005G011082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G011082F02LogY ^ 2) * q11EdgeS005G011082F02LogH6)) = q11EdgeS005G011082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G011082F02LogY ^ 2) 5 0 q11EdgeS005G011082F02LogH6 q11EdgeS005G011082F02LogH5 q11EdgeS005G011082F02LogH6_exact hBridge32
theorem q11EdgeS005G011082F02LogH4_exact : hsum (q11EdgeS005G011082F02LogY ^ 2) 4 2 = q11EdgeS005G011082F02LogH4 := by
  have hBridge1 : q11EdgeS005G011082F02LogY = N3.frac (-213181435093) (1985841820459) := by simp only [q11EdgeS005G011082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1985841820459 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1985841820459 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3943567735883915190970681 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-213181435093 : Int) * (-213181435093 : Int) * (3943567735883915190970681 : Int) = (45446324268310971918649 : Int) * 1985841820459 * 1985841820459 := by decide +kernel
  have hBridge6 : (q11EdgeS005G011082F02LogY * q11EdgeS005G011082F02LogY) = N3.frac (45446324268310971918649) (3943567735883915190970681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082F02LogY ^ 2) = (q11EdgeS005G011082F02LogY * q11EdgeS005G011082F02LogY) := pow_two q11EdgeS005G011082F02LogY
  have hBridge8 : (q11EdgeS005G011082F02LogY ^ 2) = N3.frac (45446324268310971918649) (3943567735883915190970681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082F02LogH4 = N3.frac (3980751092103442349813212) (35492109622955236718736129) := by simp only [q11EdgeS005G011082F02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G011082F02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G011082F02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3943567735883915190970681 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3943567735883915190970681 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (45446324268310971918649 : Int) * (1 : Int) * (3943567735883915190970681 : Int) = (4131484024391906538059 : Int) * 3943567735883915190970681 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G011082F02LogY ^ 2) * q11EdgeS005G011082F02LogH5) = N3.frac (4131484024391906538059) (3943567735883915190970681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3943567735883915190970681 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (35492109622955236718736129 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3943567735883915190970681 + (4131484024391906538059 : Int) * 9) * (35492109622955236718736129 : Int) = (3980751092103442349813212 : Int) * 9 * 3943567735883915190970681 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G011082F02LogY ^ 2) * q11EdgeS005G011082F02LogH5)) = N3.frac (3980751092103442349813212) (35492109622955236718736129) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (35492109622955236718736129 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (35492109622955236718736129 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3980751092103442349813212 : Int) * 35492109622955236718736129 = (3980751092103442349813212 : Int) * 35492109622955236718736129 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G011082F02LogY ^ 2) * q11EdgeS005G011082F02LogH5)) = q11EdgeS005G011082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G011082F02LogY ^ 2) 4 1 q11EdgeS005G011082F02LogH5 q11EdgeS005G011082F02LogH4 q11EdgeS005G011082F02LogH5_exact hBridge32
theorem q11EdgeS005G011082F02LogH3_exact : hsum (q11EdgeS005G011082F02LogY ^ 2) 3 3 = q11EdgeS005G011082F02LogH3 := by
  have hBridge1 : q11EdgeS005G011082F02LogY = N3.frac (-213181435093) (1985841820459) := by simp only [q11EdgeS005G011082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1985841820459 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1985841820459 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3943567735883915190970681 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-213181435093 : Int) * (-213181435093 : Int) * (3943567735883915190970681 : Int) = (45446324268310971918649 : Int) * 1985841820459 * 1985841820459 := by decide +kernel
  have hBridge6 : (q11EdgeS005G011082F02LogY * q11EdgeS005G011082F02LogY) = N3.frac (45446324268310971918649) (3943567735883915190970681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082F02LogY ^ 2) = (q11EdgeS005G011082F02LogY * q11EdgeS005G011082F02LogY) := pow_two q11EdgeS005G011082F02LogY
  have hBridge8 : (q11EdgeS005G011082F02LogY ^ 2) = N3.frac (45446324268310971918649) (3943567735883915190970681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082F02LogH3 = N3.frac (20175987417469066323979415087056791957030840023995) (139965538387541301728621891189854249158279014433849) := by simp only [q11EdgeS005G011082F02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G011082F02LogH4 = N3.frac (3980751092103442349813212) (35492109622955236718736129) := by simp only [q11EdgeS005G011082F02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3943567735883915190970681 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (35492109622955236718736129 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (139965538387541301728621891189854249158279014433849 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (45446324268310971918649 : Int) * (3980751092103442349813212 : Int) * (139965538387541301728621891189854249158279014433849 : Int) = (180910504963166077033430631363327791562409390588 : Int) * 3943567735883915190970681 * 35492109622955236718736129 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G011082F02LogY ^ 2) * q11EdgeS005G011082F02LogH4) = N3.frac (180910504963166077033430631363327791562409390588) (139965538387541301728621891189854249158279014433849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (139965538387541301728621891189854249158279014433849 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (139965538387541301728621891189854249158279014433849 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 139965538387541301728621891189854249158279014433849 + (180910504963166077033430631363327791562409390588 : Int) * 7) * (139965538387541301728621891189854249158279014433849 : Int) = (20175987417469066323979415087056791957030840023995 : Int) * 7 * 139965538387541301728621891189854249158279014433849 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G011082F02LogY ^ 2) * q11EdgeS005G011082F02LogH4)) = N3.frac (20175987417469066323979415087056791957030840023995) (139965538387541301728621891189854249158279014433849) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (139965538387541301728621891189854249158279014433849 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (139965538387541301728621891189854249158279014433849 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (20175987417469066323979415087056791957030840023995 : Int) * 139965538387541301728621891189854249158279014433849 = (20175987417469066323979415087056791957030840023995 : Int) * 139965538387541301728621891189854249158279014433849 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G011082F02LogY ^ 2) * q11EdgeS005G011082F02LogH4)) = q11EdgeS005G011082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G011082F02LogY ^ 2) 3 2 q11EdgeS005G011082F02LogH4 q11EdgeS005G011082F02LogH3 q11EdgeS005G011082F02LogH4_exact hBridge32
theorem q11EdgeS005G011082F02LogH2_exact : hsum (q11EdgeS005G011082F02LogY ^ 2) 2 4 = q11EdgeS005G011082F02LogH2 := by
  have hBridge1 : q11EdgeS005G011082F02LogY = N3.frac (-213181435093) (1985841820459) := by simp only [q11EdgeS005G011082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1985841820459 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1985841820459 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3943567735883915190970681 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-213181435093 : Int) * (-213181435093 : Int) * (3943567735883915190970681 : Int) = (45446324268310971918649 : Int) * 1985841820459 * 1985841820459 := by decide +kernel
  have hBridge6 : (q11EdgeS005G011082F02LogY * q11EdgeS005G011082F02LogY) = N3.frac (45446324268310971918649) (3943567735883915190970681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082F02LogY ^ 2) = (q11EdgeS005G011082F02LogY * q11EdgeS005G011082F02LogY) := pow_two q11EdgeS005G011082F02LogY
  have hBridge8 : (q11EdgeS005G011082F02LogY ^ 2) = N3.frac (45446324268310971918649) (3943567735883915190970681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082F02LogH2 = N3.frac (556548203653767775277713846630337746671507003658873727719021742807712894944) (2759817906603647345350153841144245510128599000640163279027654066379864905845) := by simp only [q11EdgeS005G011082F02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G011082F02LogH3 = N3.frac (20175987417469066323979415087056791957030840023995) (139965538387541301728621891189854249158279014433849) := by simp only [q11EdgeS005G011082F02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3943567735883915190970681 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (139965538387541301728621891189854249158279014433849 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (551963581320729469070030768228849102025719800128032655805530813275972981169 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (45446324268310971918649 : Int) * (20175987417469066323979415087056791957030840023995 : Int) * (551963581320729469070030768228849102025719800128032655805530813275972981169 : Int) = (916924466607661241536615680297728929157440706168214382698185906347982755 : Int) * 3943567735883915190970681 * 139965538387541301728621891189854249158279014433849 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G011082F02LogY ^ 2) * q11EdgeS005G011082F02LogH3) = N3.frac (916924466607661241536615680297728929157440706168214382698185906347982755) (551963581320729469070030768228849102025719800128032655805530813275972981169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (551963581320729469070030768228849102025719800128032655805530813275972981169 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2759817906603647345350153841144245510128599000640163279027654066379864905845 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 551963581320729469070030768228849102025719800128032655805530813275972981169 + (916924466607661241536615680297728929157440706168214382698185906347982755 : Int) * 5) * (2759817906603647345350153841144245510128599000640163279027654066379864905845 : Int) = (556548203653767775277713846630337746671507003658873727719021742807712894944 : Int) * 5 * 551963581320729469070030768228849102025719800128032655805530813275972981169 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G011082F02LogY ^ 2) * q11EdgeS005G011082F02LogH3)) = N3.frac (556548203653767775277713846630337746671507003658873727719021742807712894944) (2759817906603647345350153841144245510128599000640163279027654066379864905845) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2759817906603647345350153841144245510128599000640163279027654066379864905845 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2759817906603647345350153841144245510128599000640163279027654066379864905845 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (556548203653767775277713846630337746671507003658873727719021742807712894944 : Int) * 2759817906603647345350153841144245510128599000640163279027654066379864905845 = (556548203653767775277713846630337746671507003658873727719021742807712894944 : Int) * 2759817906603647345350153841144245510128599000640163279027654066379864905845 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G011082F02LogY ^ 2) * q11EdgeS005G011082F02LogH3)) = q11EdgeS005G011082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G011082F02LogY ^ 2) 2 3 q11EdgeS005G011082F02LogH3 q11EdgeS005G011082F02LogH2 q11EdgeS005G011082F02LogH3_exact hBridge32
theorem q11EdgeS005G011082F02LogH1_exact : hsum (q11EdgeS005G011082F02LogY ^ 2) 1 5 = q11EdgeS005G011082F02LogH1 := by
  have hBridge1 : q11EdgeS005G011082F02LogY = N3.frac (-213181435093) (1985841820459) := by simp only [q11EdgeS005G011082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1985841820459 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1985841820459 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3943567735883915190970681 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-213181435093 : Int) * (-213181435093 : Int) * (3943567735883915190970681 : Int) = (45446324268310971918649 : Int) * 1985841820459 * 1985841820459 := by decide +kernel
  have hBridge6 : (q11EdgeS005G011082F02LogY * q11EdgeS005G011082F02LogY) = N3.frac (45446324268310971918649) (3943567735883915190970681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082F02LogY ^ 2) = (q11EdgeS005G011082F02LogY * q11EdgeS005G011082F02LogY) := pow_two q11EdgeS005G011082F02LogY
  have hBridge8 : (q11EdgeS005G011082F02LogY ^ 2) = N3.frac (45446324268310971918649) (3943567735883915190970681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082F02LogH1 = N3.frac (3653136021266472462378329793311809924811236437832213276534405110431694915846613666765204584591587471) (10883528853396832076401136968580873932517836987845497138407057401870329687537428088306988932220530445) := by simp only [q11EdgeS005G011082F02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G011082F02LogH2 = N3.frac (556548203653767775277713846630337746671507003658873727719021742807712894944) (2759817906603647345350153841144245510128599000640163279027654066379864905845) := by simp only [q11EdgeS005G011082F02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3943567735883915190970681 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2759817906603647345350153841144245510128599000640163279027654066379864905845 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (10883528853396832076401136968580873932517836987845497138407057401870329687537428088306988932220530445 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (45446324268310971918649 : Int) * (556548203653767775277713846630337746671507003658873727719021742807712894944 : Int) * (10883528853396832076401136968580873932517836987845497138407057401870329687537428088306988932220530445 : Int) = (25293070134195103577950803784851947305290775217047563732052643141585020000804303996208273851410656 : Int) * 3943567735883915190970681 * 2759817906603647345350153841144245510128599000640163279027654066379864905845 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G011082F02LogY ^ 2) * q11EdgeS005G011082F02LogH2) = N3.frac (25293070134195103577950803784851947305290775217047563732052643141585020000804303996208273851410656) (10883528853396832076401136968580873932517836987845497138407057401870329687537428088306988932220530445) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (10883528853396832076401136968580873932517836987845497138407057401870329687537428088306988932220530445 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (10883528853396832076401136968580873932517836987845497138407057401870329687537428088306988932220530445 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 10883528853396832076401136968580873932517836987845497138407057401870329687537428088306988932220530445 + (25293070134195103577950803784851947305290775217047563732052643141585020000804303996208273851410656 : Int) * 3) * (10883528853396832076401136968580873932517836987845497138407057401870329687537428088306988932220530445 : Int) = (3653136021266472462378329793311809924811236437832213276534405110431694915846613666765204584591587471 : Int) * 3 * 10883528853396832076401136968580873932517836987845497138407057401870329687537428088306988932220530445 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G011082F02LogY ^ 2) * q11EdgeS005G011082F02LogH2)) = N3.frac (3653136021266472462378329793311809924811236437832213276534405110431694915846613666765204584591587471) (10883528853396832076401136968580873932517836987845497138407057401870329687537428088306988932220530445) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10883528853396832076401136968580873932517836987845497138407057401870329687537428088306988932220530445 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (10883528853396832076401136968580873932517836987845497138407057401870329687537428088306988932220530445 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3653136021266472462378329793311809924811236437832213276534405110431694915846613666765204584591587471 : Int) * 10883528853396832076401136968580873932517836987845497138407057401870329687537428088306988932220530445 = (3653136021266472462378329793311809924811236437832213276534405110431694915846613666765204584591587471 : Int) * 10883528853396832076401136968580873932517836987845497138407057401870329687537428088306988932220530445 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G011082F02LogY ^ 2) * q11EdgeS005G011082F02LogH2)) = q11EdgeS005G011082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G011082F02LogY ^ 2) 1 4 q11EdgeS005G011082F02LogH2 q11EdgeS005G011082F02LogH1 q11EdgeS005G011082F02LogH2_exact hBridge32
theorem q11EdgeS005G011082F02LogH0_exact : hsum (q11EdgeS005G011082F02LogY ^ 2) 0 6 = q11EdgeS005G011082F02LogH0 := by
  have hBridge1 : q11EdgeS005G011082F02LogY = N3.frac (-213181435093) (1985841820459) := by simp only [q11EdgeS005G011082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1985841820459 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1985841820459 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3943567735883915190970681 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-213181435093 : Int) * (-213181435093 : Int) * (3943567735883915190970681 : Int) = (45446324268310971918649 : Int) * 1985841820459 * 1985841820459 := by decide +kernel
  have hBridge6 : (q11EdgeS005G011082F02LogY * q11EdgeS005G011082F02LogY) = N3.frac (45446324268310971918649) (3943567735883915190970681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082F02LogY ^ 2) = (q11EdgeS005G011082F02LogY * q11EdgeS005G011082F02LogY) := pow_two q11EdgeS005G011082F02LogY
  have hBridge8 : (q11EdgeS005G011082F02LogY ^ 2) = N3.frac (45446324268310971918649) (3943567735883915190970681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082F02LogH0 = N3.frac (43085954843036132086873113323057154879094726906467661367413471678727243489483515672299526022539565863371731192115637842529724) (42919933238817408612593756307765539034932228503483692029247727685247146258106452720957352200322712902024715688909716262883045) := by simp only [q11EdgeS005G011082F02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G011082F02LogH1 = N3.frac (3653136021266472462378329793311809924811236437832213276534405110431694915846613666765204584591587471) (10883528853396832076401136968580873932517836987845497138407057401870329687537428088306988932220530445) := by simp only [q11EdgeS005G011082F02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3943567735883915190970681 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (10883528853396832076401136968580873932517836987845497138407057401870329687537428088306988932220530445 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (42919933238817408612593756307765539034932228503483692029247727685247146258106452720957352200322712902024715688909716262883045 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (45446324268310971918649 : Int) * (3653136021266472462378329793311809924811236437832213276534405110431694915846613666765204584591587471 : Int) * (42919933238817408612593756307765539034932228503483692029247727685247146258106452720957352200322712902024715688909716262883045 : Int) = (166021604218723474279357015291615844162498402983969338165743993480097231377062951342173822216852961347015503205921579646679 : Int) * 3943567735883915190970681 * 10883528853396832076401136968580873932517836987845497138407057401870329687537428088306988932220530445 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G011082F02LogY ^ 2) * q11EdgeS005G011082F02LogH1) = N3.frac (166021604218723474279357015291615844162498402983969338165743993480097231377062951342173822216852961347015503205921579646679) (42919933238817408612593756307765539034932228503483692029247727685247146258106452720957352200322712902024715688909716262883045) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (42919933238817408612593756307765539034932228503483692029247727685247146258106452720957352200322712902024715688909716262883045 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (42919933238817408612593756307765539034932228503483692029247727685247146258106452720957352200322712902024715688909716262883045 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 42919933238817408612593756307765539034932228503483692029247727685247146258106452720957352200322712902024715688909716262883045 + (166021604218723474279357015291615844162498402983969338165743993480097231377062951342173822216852961347015503205921579646679 : Int) * 1) * (42919933238817408612593756307765539034932228503483692029247727685247146258106452720957352200322712902024715688909716262883045 : Int) = (43085954843036132086873113323057154879094726906467661367413471678727243489483515672299526022539565863371731192115637842529724 : Int) * 1 * 42919933238817408612593756307765539034932228503483692029247727685247146258106452720957352200322712902024715688909716262883045 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G011082F02LogY ^ 2) * q11EdgeS005G011082F02LogH1)) = N3.frac (43085954843036132086873113323057154879094726906467661367413471678727243489483515672299526022539565863371731192115637842529724) (42919933238817408612593756307765539034932228503483692029247727685247146258106452720957352200322712902024715688909716262883045) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (42919933238817408612593756307765539034932228503483692029247727685247146258106452720957352200322712902024715688909716262883045 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (42919933238817408612593756307765539034932228503483692029247727685247146258106452720957352200322712902024715688909716262883045 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (43085954843036132086873113323057154879094726906467661367413471678727243489483515672299526022539565863371731192115637842529724 : Int) * 42919933238817408612593756307765539034932228503483692029247727685247146258106452720957352200322712902024715688909716262883045 = (43085954843036132086873113323057154879094726906467661367413471678727243489483515672299526022539565863371731192115637842529724 : Int) * 42919933238817408612593756307765539034932228503483692029247727685247146258106452720957352200322712902024715688909716262883045 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G011082F02LogY ^ 2) * q11EdgeS005G011082F02LogH1)) = q11EdgeS005G011082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G011082F02LogY ^ 2) 0 5 q11EdgeS005G011082F02LogH1 q11EdgeS005G011082F02LogH0 q11EdgeS005G011082F02LogH1_exact hBridge32
theorem q11EdgeS005G011082F02LogP0_exact : (q11EdgeS005G011082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G011082F02LogP0 := by
  have hBridge1 : q11EdgeS005G011082F02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G011082F02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G011082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G011082F02LogP1_exact : (q11EdgeS005G011082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G011082F02LogP1 := by
  have hBridge1 : q11EdgeS005G011082F02LogP1 = N3.frac (45446324268310971918649) (3943567735883915190970681) := by simp only [q11EdgeS005G011082F02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G011082F02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G011082F02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G011082F02LogY = N3.frac (-213181435093) (1985841820459) := by simp only [q11EdgeS005G011082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1985841820459 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1985841820459 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3943567735883915190970681 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-213181435093 : Int) * (-213181435093 : Int) * (3943567735883915190970681 : Int) = (45446324268310971918649 : Int) * 1985841820459 * 1985841820459 := by decide +kernel
  have hBridge8 : (q11EdgeS005G011082F02LogY * q11EdgeS005G011082F02LogY) = N3.frac (45446324268310971918649) (3943567735883915190970681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082F02LogY ^ 2) = (q11EdgeS005G011082F02LogY * q11EdgeS005G011082F02LogY) := pow_two q11EdgeS005G011082F02LogY
  have hBridge10 : (q11EdgeS005G011082F02LogY ^ 2) = N3.frac (45446324268310971918649) (3943567735883915190970681) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3943567735883915190970681 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3943567735883915190970681 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (45446324268310971918649 : Int) * (3943567735883915190970681 : Int) = (45446324268310971918649 : Int) * 1 * 3943567735883915190970681 := by decide +kernel
  have hBridge15 : (q11EdgeS005G011082F02LogP0 * (q11EdgeS005G011082F02LogY ^ 2)) = N3.frac (45446324268310971918649) (3943567735883915190970681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3943567735883915190970681 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3943567735883915190970681 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (45446324268310971918649 : Int) * 3943567735883915190970681 = (45446324268310971918649 : Int) * 3943567735883915190970681 := by decide +kernel
  have hBridge19 : (q11EdgeS005G011082F02LogP0 * (q11EdgeS005G011082F02LogY ^ 2)) = q11EdgeS005G011082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082F02LogY ^ 2) 0 q11EdgeS005G011082F02LogP0 q11EdgeS005G011082F02LogP1 q11EdgeS005G011082F02LogP0_exact hBridge19
theorem q11EdgeS005G011082F02LogP2_exact : (q11EdgeS005G011082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G011082F02LogP2 := by
  have hBridge1 : q11EdgeS005G011082F02LogP2 = N3.frac (2065368389500470797130425844482052240273985201) (15551726487504589080957987909983805462031001603761) := by simp only [q11EdgeS005G011082F02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G011082F02LogP1 = N3.frac (45446324268310971918649) (3943567735883915190970681) := by simp only [q11EdgeS005G011082F02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G011082F02LogY = N3.frac (-213181435093) (1985841820459) := by simp only [q11EdgeS005G011082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1985841820459 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1985841820459 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3943567735883915190970681 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-213181435093 : Int) * (-213181435093 : Int) * (3943567735883915190970681 : Int) = (45446324268310971918649 : Int) * 1985841820459 * 1985841820459 := by decide +kernel
  have hBridge8 : (q11EdgeS005G011082F02LogY * q11EdgeS005G011082F02LogY) = N3.frac (45446324268310971918649) (3943567735883915190970681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082F02LogY ^ 2) = (q11EdgeS005G011082F02LogY * q11EdgeS005G011082F02LogY) := pow_two q11EdgeS005G011082F02LogY
  have hBridge10 : (q11EdgeS005G011082F02LogY ^ 2) = N3.frac (45446324268310971918649) (3943567735883915190970681) := hBridge9.trans hBridge8
  have hInt11 : (3943567735883915190970681 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3943567735883915190970681 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (15551726487504589080957987909983805462031001603761 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (45446324268310971918649 : Int) * (45446324268310971918649 : Int) * (15551726487504589080957987909983805462031001603761 : Int) = (2065368389500470797130425844482052240273985201 : Int) * 3943567735883915190970681 * 3943567735883915190970681 := by decide +kernel
  have hBridge15 : (q11EdgeS005G011082F02LogP1 * (q11EdgeS005G011082F02LogY ^ 2)) = N3.frac (2065368389500470797130425844482052240273985201) (15551726487504589080957987909983805462031001603761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15551726487504589080957987909983805462031001603761 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (15551726487504589080957987909983805462031001603761 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2065368389500470797130425844482052240273985201 : Int) * 15551726487504589080957987909983805462031001603761 = (2065368389500470797130425844482052240273985201 : Int) * 15551726487504589080957987909983805462031001603761 := by decide +kernel
  have hBridge19 : (q11EdgeS005G011082F02LogP1 * (q11EdgeS005G011082F02LogY ^ 2)) = q11EdgeS005G011082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082F02LogY ^ 2) 1 q11EdgeS005G011082F02LogP1 q11EdgeS005G011082F02LogP2 q11EdgeS005G011082F02LogP1_exact hBridge19
theorem q11EdgeS005G011082F02LogP3_exact : (q11EdgeS005G011082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G011082F02LogP3 := by
  have hBridge1 : q11EdgeS005G011082F02LogP3 = N3.frac (93863401562757593955853733367731527585960380484082207795396401913449) (61329286813414385452225640914316566891746644458670295089503423697330331241) := by simp only [q11EdgeS005G011082F02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G011082F02LogP2 = N3.frac (2065368389500470797130425844482052240273985201) (15551726487504589080957987909983805462031001603761) := by simp only [q11EdgeS005G011082F02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G011082F02LogY = N3.frac (-213181435093) (1985841820459) := by simp only [q11EdgeS005G011082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1985841820459 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1985841820459 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3943567735883915190970681 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-213181435093 : Int) * (-213181435093 : Int) * (3943567735883915190970681 : Int) = (45446324268310971918649 : Int) * 1985841820459 * 1985841820459 := by decide +kernel
  have hBridge8 : (q11EdgeS005G011082F02LogY * q11EdgeS005G011082F02LogY) = N3.frac (45446324268310971918649) (3943567735883915190970681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082F02LogY ^ 2) = (q11EdgeS005G011082F02LogY * q11EdgeS005G011082F02LogY) := pow_two q11EdgeS005G011082F02LogY
  have hBridge10 : (q11EdgeS005G011082F02LogY ^ 2) = N3.frac (45446324268310971918649) (3943567735883915190970681) := hBridge9.trans hBridge8
  have hInt11 : (15551726487504589080957987909983805462031001603761 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3943567735883915190970681 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (61329286813414385452225640914316566891746644458670295089503423697330331241 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2065368389500470797130425844482052240273985201 : Int) * (45446324268310971918649 : Int) * (61329286813414385452225640914316566891746644458670295089503423697330331241 : Int) = (93863401562757593955853733367731527585960380484082207795396401913449 : Int) * 15551726487504589080957987909983805462031001603761 * 3943567735883915190970681 := by decide +kernel
  have hBridge15 : (q11EdgeS005G011082F02LogP2 * (q11EdgeS005G011082F02LogY ^ 2)) = N3.frac (93863401562757593955853733367731527585960380484082207795396401913449) (61329286813414385452225640914316566891746644458670295089503423697330331241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (61329286813414385452225640914316566891746644458670295089503423697330331241 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (61329286813414385452225640914316566891746644458670295089503423697330331241 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (93863401562757593955853733367731527585960380484082207795396401913449 : Int) * 61329286813414385452225640914316566891746644458670295089503423697330331241 = (93863401562757593955853733367731527585960380484082207795396401913449 : Int) * 61329286813414385452225640914316566891746644458670295089503423697330331241 := by decide +kernel
  have hBridge19 : (q11EdgeS005G011082F02LogP2 * (q11EdgeS005G011082F02LogY ^ 2)) = q11EdgeS005G011082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082F02LogY ^ 2) 2 q11EdgeS005G011082F02LogP2 q11EdgeS005G011082F02LogP3 q11EdgeS005G011082F02LogP2_exact hBridge19
theorem q11EdgeS005G011082F02LogP4_exact : (q11EdgeS005G011082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G011082F02LogP4 := by
  have hBridge1 : q11EdgeS005G011082F02LogP4 = N3.frac (4265746584347768449272097917384085411508715841078392598633375378521037247812868370367010401) (241856196742151823920025265968463865167063044174344380853490164486007326389720624184599754049345121) := by simp only [q11EdgeS005G011082F02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G011082F02LogP3 = N3.frac (93863401562757593955853733367731527585960380484082207795396401913449) (61329286813414385452225640914316566891746644458670295089503423697330331241) := by simp only [q11EdgeS005G011082F02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G011082F02LogY = N3.frac (-213181435093) (1985841820459) := by simp only [q11EdgeS005G011082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1985841820459 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1985841820459 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3943567735883915190970681 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-213181435093 : Int) * (-213181435093 : Int) * (3943567735883915190970681 : Int) = (45446324268310971918649 : Int) * 1985841820459 * 1985841820459 := by decide +kernel
  have hBridge8 : (q11EdgeS005G011082F02LogY * q11EdgeS005G011082F02LogY) = N3.frac (45446324268310971918649) (3943567735883915190970681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082F02LogY ^ 2) = (q11EdgeS005G011082F02LogY * q11EdgeS005G011082F02LogY) := pow_two q11EdgeS005G011082F02LogY
  have hBridge10 : (q11EdgeS005G011082F02LogY ^ 2) = N3.frac (45446324268310971918649) (3943567735883915190970681) := hBridge9.trans hBridge8
  have hInt11 : (61329286813414385452225640914316566891746644458670295089503423697330331241 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3943567735883915190970681 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (241856196742151823920025265968463865167063044174344380853490164486007326389720624184599754049345121 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (93863401562757593955853733367731527585960380484082207795396401913449 : Int) * (45446324268310971918649 : Int) * (241856196742151823920025265968463865167063044174344380853490164486007326389720624184599754049345121 : Int) = (4265746584347768449272097917384085411508715841078392598633375378521037247812868370367010401 : Int) * 61329286813414385452225640914316566891746644458670295089503423697330331241 * 3943567735883915190970681 := by decide +kernel
  have hBridge15 : (q11EdgeS005G011082F02LogP3 * (q11EdgeS005G011082F02LogY ^ 2)) = N3.frac (4265746584347768449272097917384085411508715841078392598633375378521037247812868370367010401) (241856196742151823920025265968463865167063044174344380853490164486007326389720624184599754049345121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (241856196742151823920025265968463865167063044174344380853490164486007326389720624184599754049345121 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (241856196742151823920025265968463865167063044174344380853490164486007326389720624184599754049345121 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4265746584347768449272097917384085411508715841078392598633375378521037247812868370367010401 : Int) * 241856196742151823920025265968463865167063044174344380853490164486007326389720624184599754049345121 = (4265746584347768449272097917384085411508715841078392598633375378521037247812868370367010401 : Int) * 241856196742151823920025265968463865167063044174344380853490164486007326389720624184599754049345121 := by decide +kernel
  have hBridge19 : (q11EdgeS005G011082F02LogP3 * (q11EdgeS005G011082F02LogY ^ 2)) = q11EdgeS005G011082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082F02LogY ^ 2) 3 q11EdgeS005G011082F02LogP3 q11EdgeS005G011082F02LogP4 q11EdgeS005G011082F02LogP3_exact hBridge19
theorem q11EdgeS005G011082F02LogP5_exact : (q11EdgeS005G011082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G011082F02LogP5 := by
  have hBridge1 : q11EdgeS005G011082F02LogP5 = N3.frac (193862502518708625627604314385016351630863645353391940916589838615248202740595613319861839009619826628693108868249) (953776294195942413613194584617011978554049522299637600649949504116603250180143393799052271118282508933882570864660361397401) := by simp only [q11EdgeS005G011082F02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G011082F02LogP4 = N3.frac (4265746584347768449272097917384085411508715841078392598633375378521037247812868370367010401) (241856196742151823920025265968463865167063044174344380853490164486007326389720624184599754049345121) := by simp only [q11EdgeS005G011082F02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G011082F02LogY = N3.frac (-213181435093) (1985841820459) := by simp only [q11EdgeS005G011082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1985841820459 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1985841820459 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3943567735883915190970681 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-213181435093 : Int) * (-213181435093 : Int) * (3943567735883915190970681 : Int) = (45446324268310971918649 : Int) * 1985841820459 * 1985841820459 := by decide +kernel
  have hBridge8 : (q11EdgeS005G011082F02LogY * q11EdgeS005G011082F02LogY) = N3.frac (45446324268310971918649) (3943567735883915190970681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082F02LogY ^ 2) = (q11EdgeS005G011082F02LogY * q11EdgeS005G011082F02LogY) := pow_two q11EdgeS005G011082F02LogY
  have hBridge10 : (q11EdgeS005G011082F02LogY ^ 2) = N3.frac (45446324268310971918649) (3943567735883915190970681) := hBridge9.trans hBridge8
  have hInt11 : (241856196742151823920025265968463865167063044174344380853490164486007326389720624184599754049345121 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3943567735883915190970681 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (953776294195942413613194584617011978554049522299637600649949504116603250180143393799052271118282508933882570864660361397401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4265746584347768449272097917384085411508715841078392598633375378521037247812868370367010401 : Int) * (45446324268310971918649 : Int) * (953776294195942413613194584617011978554049522299637600649949504116603250180143393799052271118282508933882570864660361397401 : Int) = (193862502518708625627604314385016351630863645353391940916589838615248202740595613319861839009619826628693108868249 : Int) * 241856196742151823920025265968463865167063044174344380853490164486007326389720624184599754049345121 * 3943567735883915190970681 := by decide +kernel
  have hBridge15 : (q11EdgeS005G011082F02LogP4 * (q11EdgeS005G011082F02LogY ^ 2)) = N3.frac (193862502518708625627604314385016351630863645353391940916589838615248202740595613319861839009619826628693108868249) (953776294195942413613194584617011978554049522299637600649949504116603250180143393799052271118282508933882570864660361397401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (953776294195942413613194584617011978554049522299637600649949504116603250180143393799052271118282508933882570864660361397401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (953776294195942413613194584617011978554049522299637600649949504116603250180143393799052271118282508933882570864660361397401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (193862502518708625627604314385016351630863645353391940916589838615248202740595613319861839009619826628693108868249 : Int) * 953776294195942413613194584617011978554049522299637600649949504116603250180143393799052271118282508933882570864660361397401 = (193862502518708625627604314385016351630863645353391940916589838615248202740595613319861839009619826628693108868249 : Int) * 953776294195942413613194584617011978554049522299637600649949504116603250180143393799052271118282508933882570864660361397401 := by decide +kernel
  have hBridge19 : (q11EdgeS005G011082F02LogP4 * (q11EdgeS005G011082F02LogY ^ 2)) = q11EdgeS005G011082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082F02LogY ^ 2) 4 q11EdgeS005G011082F02LogP4 q11EdgeS005G011082F02LogP5 q11EdgeS005G011082F02LogP4_exact hBridge19
theorem q11EdgeS005G011082F02LogP6_exact : (q11EdgeS005G011082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G011082F02LogP6 := by
  have hBridge1 : q11EdgeS005G011082F02LogP6 = N3.frac (8810338152931484731243060099866472082120238588986689308593685531969283900841675533306373098505104948985947290138265980746896028487075601) (3761281421042043625470533796956752826491448202579518257243672644878465020464673204102349151605777150528214608680060747058204891856266754682780600081) := by simp only [q11EdgeS005G011082F02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G011082F02LogP5 = N3.frac (193862502518708625627604314385016351630863645353391940916589838615248202740595613319861839009619826628693108868249) (953776294195942413613194584617011978554049522299637600649949504116603250180143393799052271118282508933882570864660361397401) := by simp only [q11EdgeS005G011082F02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G011082F02LogY = N3.frac (-213181435093) (1985841820459) := by simp only [q11EdgeS005G011082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1985841820459 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1985841820459 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3943567735883915190970681 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-213181435093 : Int) * (-213181435093 : Int) * (3943567735883915190970681 : Int) = (45446324268310971918649 : Int) * 1985841820459 * 1985841820459 := by decide +kernel
  have hBridge8 : (q11EdgeS005G011082F02LogY * q11EdgeS005G011082F02LogY) = N3.frac (45446324268310971918649) (3943567735883915190970681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082F02LogY ^ 2) = (q11EdgeS005G011082F02LogY * q11EdgeS005G011082F02LogY) := pow_two q11EdgeS005G011082F02LogY
  have hBridge10 : (q11EdgeS005G011082F02LogY ^ 2) = N3.frac (45446324268310971918649) (3943567735883915190970681) := hBridge9.trans hBridge8
  have hInt11 : (953776294195942413613194584617011978554049522299637600649949504116603250180143393799052271118282508933882570864660361397401 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3943567735883915190970681 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3761281421042043625470533796956752826491448202579518257243672644878465020464673204102349151605777150528214608680060747058204891856266754682780600081 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (193862502518708625627604314385016351630863645353391940916589838615248202740595613319861839009619826628693108868249 : Int) * (45446324268310971918649 : Int) * (3761281421042043625470533796956752826491448202579518257243672644878465020464673204102349151605777150528214608680060747058204891856266754682780600081 : Int) = (8810338152931484731243060099866472082120238588986689308593685531969283900841675533306373098505104948985947290138265980746896028487075601 : Int) * 953776294195942413613194584617011978554049522299637600649949504116603250180143393799052271118282508933882570864660361397401 * 3943567735883915190970681 := by decide +kernel
  have hBridge15 : (q11EdgeS005G011082F02LogP5 * (q11EdgeS005G011082F02LogY ^ 2)) = N3.frac (8810338152931484731243060099866472082120238588986689308593685531969283900841675533306373098505104948985947290138265980746896028487075601) (3761281421042043625470533796956752826491448202579518257243672644878465020464673204102349151605777150528214608680060747058204891856266754682780600081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3761281421042043625470533796956752826491448202579518257243672644878465020464673204102349151605777150528214608680060747058204891856266754682780600081 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3761281421042043625470533796956752826491448202579518257243672644878465020464673204102349151605777150528214608680060747058204891856266754682780600081 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8810338152931484731243060099866472082120238588986689308593685531969283900841675533306373098505104948985947290138265980746896028487075601 : Int) * 3761281421042043625470533796956752826491448202579518257243672644878465020464673204102349151605777150528214608680060747058204891856266754682780600081 = (8810338152931484731243060099866472082120238588986689308593685531969283900841675533306373098505104948985947290138265980746896028487075601 : Int) * 3761281421042043625470533796956752826491448202579518257243672644878465020464673204102349151605777150528214608680060747058204891856266754682780600081 := by decide +kernel
  have hBridge19 : (q11EdgeS005G011082F02LogP5 * (q11EdgeS005G011082F02LogY ^ 2)) = q11EdgeS005G011082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082F02LogY ^ 2) 5 q11EdgeS005G011082F02LogP5 q11EdgeS005G011082F02LogP6 q11EdgeS005G011082F02LogP5_exact hBridge19
def q11EdgeS005G011082F02LogPositive : QI := ⟨((175719611873 : Rat) / 68719476736), ((2811513789971 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G011082F02LogPositive_exact : logPos q11EdgeS005G011082F02LogArgument q11EdgeS005G011082F02LogK = q11EdgeS005G011082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G011082F02LogArgument q11EdgeS005G011082F02LogK q11EdgeS005G011082F02LogDown q11EdgeS005G011082F02LogUp q11EdgeS005G011082F02LogY q11EdgeS005G011082F02LogH0 q11EdgeS005G011082F02LogP6 q11EdgeS005G011082F02LogPositive
    q11EdgeS005G011082F02LogDown_exact q11EdgeS005G011082F02LogUp_exact q11EdgeS005G011082F02LogY_exact q11EdgeS005G011082F02LogH0_exact q11EdgeS005G011082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G011082F02LogDown = N3.frac (886330192683) (1099511627776) := by simp only [q11EdgeS005G011082F02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G011082F02LogUp = N3.frac (221582548171) (274877906944) := by simp only [q11EdgeS005G011082F02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G011082F02LogY = N3.frac (-213181435093) (1985841820459) := by simp only [q11EdgeS005G011082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G011082F02LogH0 = N3.frac (43085954843036132086873113323057154879094726906467661367413471678727243489483515672299526022539565863371731192115637842529724) (42919933238817408612593756307765539034932228503483692029247727685247146258106452720957352200322712902024715688909716262883045) := by simp only [q11EdgeS005G011082F02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G011082F02LogP6 = N3.frac (8810338152931484731243060099866472082120238588986689308593685531969283900841675533306373098505104948985947290138265980746896028487075601) (3761281421042043625470533796956752826491448202579518257243672644878465020464673204102349151605777150528214608680060747058204891856266754682780600081) := by simp only [q11EdgeS005G011082F02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (886330192683 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G011082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1985841820459 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-213181435093 : Int) * 1 < (0 : Int) * 1985841820459 := by decide +kernel
  have hBridge16 : q11EdgeS005G011082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G011082F02LogY) = N3.frac (213181435093) (1985841820459) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-213181435093) (1985841820459))
  have hInt18 : (1985841820459 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (42919933238817408612593756307765539034932228503483692029247727685247146258106452720957352200322712902024715688909716262883045 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (85232198356951906723534050500030132315675242645047824202779815418760287082532747957600762234789285436642368310676369260376824294605217655 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-213181435093 : Int) * (43085954843036132086873113323057154879094726906467661367413471678727243489483515672299526022539565863371731192115637842529724 : Int) * (85232198356951906723534050500030132315675242645047824202779815418760287082532747957600762234789285436642368310676369260376824294605217655 : Int) = (-9185125685790636195531515245206142403186980786609696433700758637972385606804136924387769664828682915126779219263043362077544911829204332 : Int) * 1985841820459 * 42919933238817408612593756307765539034932228503483692029247727685247146258106452720957352200322712902024715688909716262883045 := by decide +kernel
  have hBridge22 : (q11EdgeS005G011082F02LogY * q11EdgeS005G011082F02LogH0) = N3.frac (-9185125685790636195531515245206142403186980786609696433700758637972385606804136924387769664828682915126779219263043362077544911829204332) (85232198356951906723534050500030132315675242645047824202779815418760287082532747957600762234789285436642368310676369260376824294605217655) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (85232198356951906723534050500030132315675242645047824202779815418760287082532747957600762234789285436642368310676369260376824294605217655 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (85232198356951906723534050500030132315675242645047824202779815418760287082532747957600762234789285436642368310676369260376824294605217655 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-9185125685790636195531515245206142403186980786609696433700758637972385606804136924387769664828682915126779219263043362077544911829204332 : Int) * (85232198356951906723534050500030132315675242645047824202779815418760287082532747957600762234789285436642368310676369260376824294605217655 : Int) = (-18370251371581272391063030490412284806373961573219392867401517275944771213608273848775539329657365830253558438526086724155089823658408664 : Int) * 1 * 85232198356951906723534050500030132315675242645047824202779815418760287082532747957600762234789285436642368310676369260376824294605217655 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G011082F02LogY * q11EdgeS005G011082F02LogH0)) = N3.frac (-18370251371581272391063030490412284806373961573219392867401517275944771213608273848775539329657365830253558438526086724155089823658408664) (85232198356951906723534050500030132315675242645047824202779815418760287082532747957600762234789285436642368310676369260376824294605217655) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1985841820459 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (3761281421042043625470533796956752826491448202579518257243672644878465020464673204102349151605777150528214608680060747058204891856266754682780600081 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (7469309944420746381982101215811083507053071260405813955672001948664510399045119325733125506183250679706415371944250137032773131276467995886772989924941482857179 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (213181435093 : Int) * (8810338152931484731243060099866472082120238588986689308593685531969283900841675533306373098505104948985947290138265980746896028487075601 : Int) * (7469309944420746381982101215811083507053071260405813955672001948664510399045119325733125506183250679706415371944250137032773131276467995886772989924941482857179 : Int) = (1878200531096544819909612965886382416141412208579739811480921819343163072376969500772918736382207326011400798401729988170164403358136986223965465893 : Int) * 1985841820459 * 3761281421042043625470533796956752826491448202579518257243672644878465020464673204102349151605777150528214608680060747058204891856266754682780600081 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G011082F02LogY) * q11EdgeS005G011082F02LogP6) = N3.frac (1878200531096544819909612965886382416141412208579739811480921819343163072376969500772918736382207326011400798401729988170164403358136986223965465893) (7469309944420746381982101215811083507053071260405813955672001948664510399045119325733125506183250679706415371944250137032773131276467995886772989924941482857179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1985841820459 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1985841820459 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (3943567735883915190970681 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-213181435093 : Int) * (-213181435093 : Int) * (3943567735883915190970681 : Int) = (45446324268310971918649 : Int) * 1985841820459 * 1985841820459 := by decide +kernel
  have hBridge37 : (q11EdgeS005G011082F02LogY * q11EdgeS005G011082F02LogY) = N3.frac (45446324268310971918649) (3943567735883915190970681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G011082F02LogY ^ 2) = (q11EdgeS005G011082F02LogY * q11EdgeS005G011082F02LogY) := pow_two q11EdgeS005G011082F02LogY
  have hBridge39 : (q11EdgeS005G011082F02LogY ^ 2) = N3.frac (45446324268310971918649) (3943567735883915190970681) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (3943567735883915190970681 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (3943567735883915190970681 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 3943567735883915190970681 - (45446324268310971918649 : Int) * 1) * (3943567735883915190970681 : Int) = (3898121411615604219052032 : Int) * 1 * 3943567735883915190970681 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G011082F02LogY ^ 2)) = N3.frac (3898121411615604219052032) (3943567735883915190970681) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (7469309944420746381982101215811083507053071260405813955672001948664510399045119325733125506183250679706415371944250137032773131276467995886772989924941482857179 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (3943567735883915190970681 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (7383232386095612204531160074349636991411404601634592970991319521417913343148372283460385501404296198334403009177518002925795201760368136537940201211737447333888 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (3898121411615604219052032 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1878200531096544819909612965886382416141412208579739811480921819343163072376969500772918736382207326011400798401729988170164403358136986223965465893 : Int) * 3943567735883915190970681 * (7383232386095612204531160074349636991411404601634592970991319521417913343148372283460385501404296198334403009177518002925795201760368136537940201211737447333888 : Int) = (1878200531096544819909612965886382416141412208579739811480921819343163072376969500772918736382207326011400798401729988170164403358136986223965465893 : Int) * 7469309944420746381982101215811083507053071260405813955672001948664510399045119325733125506183250679706415371944250137032773131276467995886772989924941482857179 * (3898121411615604219052032 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G011082F02LogY) * q11EdgeS005G011082F02LogP6) / ((1 : Rat) - (q11EdgeS005G011082F02LogY ^ 2))) = N3.frac (1878200531096544819909612965886382416141412208579739811480921819343163072376969500772918736382207326011400798401729988170164403358136986223965465893) (7383232386095612204531160074349636991411404601634592970991319521417913343148372283460385501404296198334403009177518002925795201760368136537940201211737447333888) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (7383232386095612204531160074349636991411404601634592970991319521417913343148372283460385501404296198334403009177518002925795201760368136537940201211737447333888 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (3691616193047806102265580037174818495705702300817296485495659760708956671574186141730192750702148099167201504588759001462897600880184068268970100605868723666944 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (1878200531096544819909612965886382416141412208579739811480921819343163072376969500772918736382207326011400798401729988170164403358136986223965465893 : Int) * (3691616193047806102265580037174818495705702300817296485495659760708956671574186141730192750702148099167201504588759001462897600880184068268970100605868723666944 : Int) = (1878200531096544819909612965886382416141412208579739811480921819343163072376969500772918736382207326011400798401729988170164403358136986223965465893 : Int) * 1 * 7383232386095612204531160074349636991411404601634592970991319521417913343148372283460385501404296198334403009177518002925795201760368136537940201211737447333888 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G011082F02LogY) * q11EdgeS005G011082F02LogP6) / ((1 : Rat) - (q11EdgeS005G011082F02LogY ^ 2)))) = N3.frac (1878200531096544819909612965886382416141412208579739811480921819343163072376969500772918736382207326011400798401729988170164403358136986223965465893) (3691616193047806102265580037174818495705702300817296485495659760708956671574186141730192750702148099167201504588759001462897600880184068268970100605868723666944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS005G011082F02LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS005G011082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS005G011082F02LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G011082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((221582548171 : Int) * 1099511627776 - (886330192683 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G011082F02LogUp - q11EdgeS005G011082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (886330192683 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (886330192683 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (886330192683 : Int) = (1 : Int) * 1099511627776 * (886330192683 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G011082F02LogUp - q11EdgeS005G011082F02LogDown) / q11EdgeS005G011082F02LogDown) = N3.frac (1) (886330192683) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (85232198356951906723534050500030132315675242645047824202779815418760287082532747957600762234789285436642368310676369260376824294605217655 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (3691616193047806102265580037174818495705702300817296485495659760708956671574186141730192750702148099167201504588759001462897600880184068268970100605868723666944 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (55374242895717091533983700557622277435585534512259447282434896410634350073612792125952891260532221487508022568831385021943464013202761024034551509088030855004160 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-18370251371581272391063030490412284806373961573219392867401517275944771213608273848775539329657365830253558438526086724155089823658408664 : Int) * 3691616193047806102265580037174818495705702300817296485495659760708956671574186141730192750702148099167201504588759001462897600880184068268970100605868723666944 - (1878200531096544819909612965886382416141412208579739811480921819343163072376969500772918736382207326011400798401729988170164403358136986223965465893 : Int) * 85232198356951906723534050500030132315675242645047824202779815418760287082532747957600762234789285436642368310676369260376824294605217655) * (55374242895717091533983700557622277435585534512259447282434896410634350073612792125952891260532221487508022568831385021943464013202761024034551509088030855004160 : Int) = (-11934911701415152855236077023951093169660222746270171245812283440108103989458895941694365863246597237213763576571758747787904417798253968304642875808217437922603 : Int) * 85232198356951906723534050500030132315675242645047824202779815418760287082532747957600762234789285436642368310676369260376824294605217655 * 3691616193047806102265580037174818495705702300817296485495659760708956671574186141730192750702148099167201504588759001462897600880184068268970100605868723666944 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G011082F02LogY * q11EdgeS005G011082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G011082F02LogY) * q11EdgeS005G011082F02LogP6) / ((1 : Rat) - (q11EdgeS005G011082F02LogY ^ 2))))) = N3.frac (-11934911701415152855236077023951093169660222746270171245812283440108103989458895941694365863246597237213763576571758747787904417798253968304642875808217437922603) (55374242895717091533983700557622277435585534512259447282434896410634350073612792125952891260532221487508022568831385021943464013202761024034551509088030855004160) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G011082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (55374242895717091533983700557622277435585534512259447282434896410634350073612792125952891260532221487508022568831385021943464013202761024034551509088030855004160 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (5280899324008664277456636482012012237127831889368004539721955910743174559937743389697350622227880619765093094714296819872232819862629034427123213681033216000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-11934911701415152855236077023951093169660222746270171245812283440108103989458895941694365863246597237213763576571758747787904417798253968304642875808217437922603 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 55374242895717091533983700557622277435585534512259447282434896410634350073612792125952891260532221487508022568831385021943464013202761024034551509088030855004160) * (5280899324008664277456636482012012237127831889368004539721955910743174559937743389697350622227880619765093094714296819872232819862629034427123213681033216000000000000000000000 : Int) = (13503560033208501980876189359506359175343006433822222865967479518486291361657626773767346015277442263314292944999674390442460312632066868400926771888272597455441805597437833413 : Int) * 55374242895717091533983700557622277435585534512259447282434896410634350073612792125952891260532221487508022568831385021943464013202761024034551509088030855004160 * 250000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G011082F02LogY * q11EdgeS005G011082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G011082F02LogY) * q11EdgeS005G011082F02LogP6) / ((1 : Rat) - (q11EdgeS005G011082F02LogY ^ 2))))) + ((q11EdgeS005G011082F02LogK : Rat) * L2.lo)) = N3.frac (13503560033208501980876189359506359175343006433822222865967479518486291361657626773767346015277442263314292944999674390442460312632066868400926771888272597455441805597437833413) (5280899324008664277456636482012012237127831889368004539721955910743174559937743389697350622227880619765093094714296819872232819862629034427123213681033216000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (85232198356951906723534050500030132315675242645047824202779815418760287082532747957600762234789285436642368310676369260376824294605217655 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (3691616193047806102265580037174818495705702300817296485495659760708956671574186141730192750702148099167201504588759001462897600880184068268970100605868723666944 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (55374242895717091533983700557622277435585534512259447282434896410634350073612792125952891260532221487508022568831385021943464013202761024034551509088030855004160 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-18370251371581272391063030490412284806373961573219392867401517275944771213608273848775539329657365830253558438526086724155089823658408664 : Int) * 3691616193047806102265580037174818495705702300817296485495659760708956671574186141730192750702148099167201504588759001462897600880184068268970100605868723666944 + (1878200531096544819909612965886382416141412208579739811480921819343163072376969500772918736382207326011400798401729988170164403358136986223965465893 : Int) * 85232198356951906723534050500030132315675242645047824202779815418760287082532747957600762234789285436642368310676369260376824294605217655) * (55374242895717091533983700557622277435585534512259447282434896410634350073612792125952891260532221487508022568831385021943464013202761024034551509088030855004160 : Int) = (-11934911701358806839303180679353804780683631273785928879554891245763676334878601049523056778223409675122297356791416723835852518153149036203898766221498473945813 : Int) * 85232198356951906723534050500030132315675242645047824202779815418760287082532747957600762234789285436642368310676369260376824294605217655 * 3691616193047806102265580037174818495705702300817296485495659760708956671574186141730192750702148099167201504588759001462897600880184068268970100605868723666944 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G011082F02LogY * q11EdgeS005G011082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G011082F02LogY) * q11EdgeS005G011082F02LogP6) / ((1 : Rat) - (q11EdgeS005G011082F02LogY ^ 2))))) = N3.frac (-11934911701358806839303180679353804780683631273785928879554891245763676334878601049523056778223409675122297356791416723835852518153149036203898766221498473945813) (55374242895717091533983700557622277435585534512259447282434896410634350073612792125952891260532221487508022568831385021943464013202761024034551509088030855004160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (55374242895717091533983700557622277435585534512259447282434896410634350073612792125952891260532221487508022568831385021943464013202761024034551509088030855004160 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (886330192683 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (55374242895717091533983700557622277435585534512259447282434896410634350073612792125952891260532221487508022568831385021943464013202761024034551509088030855004160 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-11934911701358806839303180679353804780683631273785928879554891245763676334878601049523056778223409675122297356791416723835852518153149036203898766221498473945813 : Int) * 886330192683 + (1 : Int) * 55374242895717091533983700557622277435585534512259447282434896410634350073612792125952891260532221487508022568831385021943464013202761024034551509088030855004160) * (55374242895717091533983700557622277435585534512259447282434896410634350073612792125952891260532221487508022568831385021943464013202761024034551509088030855004160 : Int) = (-11934911701296330977200261276922244885568530795439624382007397709113965985308469085297683013047617706111423013640212362971026188789805988697694148995397258222293 : Int) * 55374242895717091533983700557622277435585534512259447282434896410634350073612792125952891260532221487508022568831385021943464013202761024034551509088030855004160 * 886330192683 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G011082F02LogY * q11EdgeS005G011082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G011082F02LogY) * q11EdgeS005G011082F02LogP6) / ((1 : Rat) - (q11EdgeS005G011082F02LogY ^ 2))))) + ((q11EdgeS005G011082F02LogUp - q11EdgeS005G011082F02LogDown) / q11EdgeS005G011082F02LogDown)) = N3.frac (-11934911701296330977200261276922244885568530795439624382007397709113965985308469085297683013047617706111423013640212362971026188789805988697694148995397258222293) (55374242895717091533983700557622277435585534512259447282434896410634350073612792125952891260532221487508022568831385021943464013202761024034551509088030855004160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G011082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (55374242895717091533983700557622277435585534512259447282434896410634350073612792125952891260532221487508022568831385021943464013202761024034551509088030855004160 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (5280899324008664277456636482012012237127831889368004539721955910743174559937743389697350622227880619765093094714296819872232819862629034427123213681033216000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-11934911701296330977200261276922244885568530795439624382007397709113965985308469085297683013047617706111423013640212362971026188789805988697694148995397258222293 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 55374242895717091533983700557622277435585534512259447282434896410634350073612792125952891260532221487508022568831385021943464013202761024034551509088030855004160) * (5280899324008664277456636482012012237127831889368004539721955910743174559937743389697350622227880619765093094714296819872232819862629034427123213681033216000000000000000000000 : Int) = (13503560033219833718228304296202575439135771741540598641642988768082236318749927803167143478741552704484618427174898243626865669924602032251207779928284120110590140676283060027 : Int) * 55374242895717091533983700557622277435585534512259447282434896410634350073612792125952891260532221487508022568831385021943464013202761024034551509088030855004160 * 125000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G011082F02LogY * q11EdgeS005G011082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G011082F02LogY) * q11EdgeS005G011082F02LogP6) / ((1 : Rat) - (q11EdgeS005G011082F02LogY ^ 2))))) + ((q11EdgeS005G011082F02LogUp - q11EdgeS005G011082F02LogDown) / q11EdgeS005G011082F02LogDown)) + ((q11EdgeS005G011082F02LogK : Rat) * L2.hi)) = N3.frac (13503560033219833718228304296202575439135771741540598641642988768082236318749927803167143478741552704484618427174898243626865669924602032251207779928284120110590140676283060027) (5280899324008664277456636482012012237127831889368004539721955910743174559937743389697350622227880619765093094714296819872232819862629034427123213681033216000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (5280899324008664277456636482012012237127831889368004539721955910743174559937743389697350622227880619765093094714296819872232819862629034427123213681033216000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (2811513789968 : Int) * 5280899324008664277456636482012012237127831889368004539721955910743174559937743389697350622227880619765093094714296819872232819862629034427123213681033216000000000000000000000 ≤ (13503560033208501980876189359506359175343006433822222865967479518486291361657626773767346015277442263314292944999674390442460312632066868400926771888272597455441805597437833413 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (13503560033208501980876189359506359175343006433822222865967479518486291361657626773767346015277442263314292944999674390442460312632066868400926771888272597455441805597437833413 : Int) * 1099511627776 < ((2811513789968 : Int)+1) * 5280899324008664277456636482012012237127831889368004539721955910743174559937743389697350622227880619765093094714296819872232819862629034427123213681033216000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G011082F02LogY * q11EdgeS005G011082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G011082F02LogY) * q11EdgeS005G011082F02LogP6) / ((1 : Rat) - (q11EdgeS005G011082F02LogY ^ 2))))) + ((q11EdgeS005G011082F02LogK : Rat) * L2.lo))) = N3.frac (2811513789968) 1099511627776 := root129_rdn_cert (2811513789968 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (5280899324008664277456636482012012237127831889368004539721955910743174559937743389697350622227880619765093094714296819872232819862629034427123213681033216000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((2811513789971 : Int)-1) * 5280899324008664277456636482012012237127831889368004539721955910743174559937743389697350622227880619765093094714296819872232819862629034427123213681033216000000000000000000000 < (13503560033219833718228304296202575439135771741540598641642988768082236318749927803167143478741552704484618427174898243626865669924602032251207779928284120110590140676283060027 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (13503560033219833718228304296202575439135771741540598641642988768082236318749927803167143478741552704484618427174898243626865669924602032251207779928284120110590140676283060027 : Int) * 1099511627776 ≤ (2811513789971 : Int) * 5280899324008664277456636482012012237127831889368004539721955910743174559937743389697350622227880619765093094714296819872232819862629034427123213681033216000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G011082F02LogY * q11EdgeS005G011082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G011082F02LogY) * q11EdgeS005G011082F02LogP6) / ((1 : Rat) - (q11EdgeS005G011082F02LogY ^ 2))))) + ((q11EdgeS005G011082F02LogUp - q11EdgeS005G011082F02LogDown) / q11EdgeS005G011082F02LogDown)) + ((q11EdgeS005G011082F02LogK : Rat) * L2.hi))) = N3.frac (2811513789971) 1099511627776 := root129_rup_cert (2811513789971 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G011082F02LogPositive.lo = N3.frac (175719611873) (68719476736) := by simp only [q11EdgeS005G011082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G011082F02LogPositive.hi = N3.frac (2811513789971) (1099511627776) := by simp only [q11EdgeS005G011082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (2811513789968 : Int) * 68719476736 = (175719611873 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G011082F02LogY * q11EdgeS005G011082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G011082F02LogY) * q11EdgeS005G011082F02LogP6) / ((1 : Rat) - (q11EdgeS005G011082F02LogY ^ 2))))) + ((q11EdgeS005G011082F02LogK : Rat) * L2.lo))) = q11EdgeS005G011082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (2811513789971 : Int) * 1099511627776 = (2811513789971 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G011082F02LogY * q11EdgeS005G011082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G011082F02LogY) * q11EdgeS005G011082F02LogP6) / ((1 : Rat) - (q11EdgeS005G011082F02LogY ^ 2))))) + ((q11EdgeS005G011082F02LogUp - q11EdgeS005G011082F02LogDown) / q11EdgeS005G011082F02LogDown)) + ((q11EdgeS005G011082F02LogK : Rat) * L2.hi))) = q11EdgeS005G011082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G011082F02LogValue : QI := ⟨((175719611873 : Rat) / 68719476736), ((2811513789971 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G011082F02LogValue_exact : logI q11EdgeS005G011082F02LogArgument = q11EdgeS005G011082F02LogValue := by
  refine q11LogI082_exact q11EdgeS005G011082F02LogArgument q11EdgeS005G011082F02LogK q11EdgeS005G011082F02LogPositive q11EdgeS005G011082F02LogValue q11EdgeS005G011082F02LogK_exact q11EdgeS005G011082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G011082F02LogArgument = N3.frac (7330384290517414033315185977369130608237801) (568343690507555038615793327924970025000000) := by simp only [q11EdgeS005G011082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (568343690507555038615793327924970025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 568343690507555038615793327924970025000000 < (7330384290517414033315185977369130608237801 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G011082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G011082F02LogPositive.lo = N3.frac (175719611873) (68719476736) := by simp only [q11EdgeS005G011082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G011082F02LogPositive.hi = N3.frac (2811513789971) (1099511627776) := by simp only [q11EdgeS005G011082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G011082F02LogValue.lo = N3.frac (175719611873) (68719476736) := by simp only [q11EdgeS005G011082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G011082F02LogValue.hi = N3.frac (2811513789971) (1099511627776) := by simp only [q11EdgeS005G011082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (175719611873 : Int) * 68719476736 = (175719611873 : Int) * 68719476736 := by decide +kernel
  have hBridge16 : q11EdgeS005G011082F02LogPositive.lo = q11EdgeS005G011082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2811513789971 : Int) * 1099511627776 = (2811513789971 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G011082F02LogPositive.hi = q11EdgeS005G011082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G011082F02AtanMagnitude : Rat := ((2570418183070702642349 : Rat) / 850490831612500000000)
def q11EdgeS005G011082F02AtanReduced : Rat := ((850490831612500000000 : Rat) / 2570418183070702642349)
def q11EdgeS005G011082F02AtanRatio : Rat := ((831545143379297357651 : Rat) / 11132163563895310569396)
def q11EdgeS005G011082F02AtanDown : Rat := ((41065402467 : Rat) / 549755813888)
def q11EdgeS005G011082F02AtanUp : Rat := ((82130804935 : Rat) / 1099511627776)
def q11EdgeS005G011082F02AtanIndex : Nat := 1
theorem q11EdgeS005G011082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G011082F02AtanArgument = q11EdgeS005G011082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS005G011082F02AtanArgument = N3.frac (2570418183070702642349) (850490831612500000000) := by simp only [q11EdgeS005G011082F02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (850490831612500000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 850490831612500000000 ≤ (2570418183070702642349 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G011082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G011082F02AtanMagnitude = N3.frac (2570418183070702642349) (850490831612500000000) := by simp only [q11EdgeS005G011082F02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (850490831612500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (850490831612500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2570418183070702642349 : Int) * 850490831612500000000 = (2570418183070702642349 : Int) * 850490831612500000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G011082F02AtanArgument = q11EdgeS005G011082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G011082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS005G011082F02AtanMagnitude = q11EdgeS005G011082F02AtanReduced := by
  have hBridge1 : q11EdgeS005G011082F02AtanMagnitude = N3.frac (2570418183070702642349) (850490831612500000000) := by simp only [q11EdgeS005G011082F02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (850490831612500000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 850490831612500000000 < (2570418183070702642349 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G011082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (850490831612500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (2570418183070702642349 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2570418183070702642349 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 850490831612500000000 * (2570418183070702642349 : Int) = (850490831612500000000 : Int) * 1 * (2570418183070702642349 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G011082F02AtanMagnitude) = N3.frac (850490831612500000000) (2570418183070702642349) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G011082F02AtanReduced = N3.frac (850490831612500000000) (2570418183070702642349) := by simp only [q11EdgeS005G011082F02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (2570418183070702642349 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (2570418183070702642349 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (850490831612500000000 : Int) * 2570418183070702642349 = (850490831612500000000 : Int) * 2570418183070702642349 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G011082F02AtanMagnitude) = q11EdgeS005G011082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G011082F02AtanIndex_exact : atIdx q11EdgeS005G011082F02AtanReduced = q11EdgeS005G011082F02AtanIndex := by
  have hBridge1 : q11EdgeS005G011082F02AtanReduced = N3.frac (850490831612500000000) (2570418183070702642349) := by simp only [q11EdgeS005G011082F02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (2570418183070702642349 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 2570418183070702642349 ≤ (850490831612500000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G011082F02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (2570418183070702642349 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (850490831612500000000 : Int) * 8 < (3 : Int) * 2570418183070702642349 := by decide +kernel
  have hBridge25 : q11EdgeS005G011082F02AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G011082F02AtanIndex]
theorem q11EdgeS005G011082F02AtanRatio_exact : (q11EdgeS005G011082F02AtanReduced - (q11EdgeS005G011082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS005G011082F02AtanReduced * ((q11EdgeS005G011082F02AtanIndex : Rat) / 4)) = q11EdgeS005G011082F02AtanRatio := by
  have hBridge1 : q11EdgeS005G011082F02AtanReduced = N3.frac (850490831612500000000) (2570418183070702642349) := by simp only [q11EdgeS005G011082F02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G011082F02AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G011082F02AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G011082F02AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G011082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2570418183070702642349 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (10281672732282810569396 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((850490831612500000000 : Int) * 4 - (1 : Int) * 2570418183070702642349) * (10281672732282810569396 : Int) = (831545143379297357651 : Int) * 2570418183070702642349 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G011082F02AtanReduced - ((q11EdgeS005G011082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (831545143379297357651) (10281672732282810569396) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2570418183070702642349 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2570418183070702642349 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (850490831612500000000 : Int) * (1 : Int) * (2570418183070702642349 : Int) = (212622707903125000000 : Int) * 2570418183070702642349 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G011082F02AtanReduced * ((q11EdgeS005G011082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (212622707903125000000) (2570418183070702642349) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2570418183070702642349 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2570418183070702642349 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 2570418183070702642349 + (212622707903125000000 : Int) * 1) * (2570418183070702642349 : Int) = (2783040890973827642349 : Int) * 1 * 2570418183070702642349 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G011082F02AtanReduced * ((q11EdgeS005G011082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2783040890973827642349) (2570418183070702642349) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (10281672732282810569396 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (2570418183070702642349 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11132163563895310569396 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2783040890973827642349 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (831545143379297357651 : Int) * 2570418183070702642349 * (11132163563895310569396 : Int) = (831545143379297357651 : Int) * 10281672732282810569396 * (2783040890973827642349 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G011082F02AtanReduced - ((q11EdgeS005G011082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G011082F02AtanReduced * ((q11EdgeS005G011082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (831545143379297357651) (11132163563895310569396) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G011082F02AtanRatio = N3.frac (831545143379297357651) (11132163563895310569396) := by simp only [q11EdgeS005G011082F02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (11132163563895310569396 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (11132163563895310569396 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (831545143379297357651 : Int) * 11132163563895310569396 = (831545143379297357651 : Int) * 11132163563895310569396 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G011082F02AtanReduced - ((q11EdgeS005G011082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G011082F02AtanReduced * ((q11EdgeS005G011082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G011082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G011082F02AtanDown_exact : rdn q11EdgeS005G011082F02AtanRatio = q11EdgeS005G011082F02AtanDown := by
  have hBridge1 : q11EdgeS005G011082F02AtanRatio = N3.frac (831545143379297357651) (11132163563895310569396) := by simp only [q11EdgeS005G011082F02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (11132163563895310569396 : Nat) := by decide +kernel
  have hInt3 : (82130804934 : Int) * 11132163563895310569396 ≤ (831545143379297357651 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (831545143379297357651 : Int) * 1099511627776 < ((82130804934 : Int)+1) * 11132163563895310569396 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G011082F02AtanRatio) = N3.frac (82130804934) 1099511627776 := root129_rdn_cert (82130804934 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G011082F02AtanDown = N3.frac (41065402467) (549755813888) := by simp only [q11EdgeS005G011082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (82130804934 : Int) * 549755813888 = (41065402467 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G011082F02AtanRatio) = q11EdgeS005G011082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G011082F02AtanUp_exact : rup q11EdgeS005G011082F02AtanRatio = q11EdgeS005G011082F02AtanUp := by
  have hBridge1 : q11EdgeS005G011082F02AtanRatio = N3.frac (831545143379297357651) (11132163563895310569396) := by simp only [q11EdgeS005G011082F02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (11132163563895310569396 : Nat) := by decide +kernel
  have hInt3 : ((82130804935 : Int)-1) * 11132163563895310569396 < (831545143379297357651 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (831545143379297357651 : Int) * 1099511627776 ≤ (82130804935 : Int) * 11132163563895310569396 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G011082F02AtanRatio) = N3.frac (82130804935) 1099511627776 := root129_rup_cert (82130804935 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G011082F02AtanUp = N3.frac (82130804935) (1099511627776) := by simp only [q11EdgeS005G011082F02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (82130804935 : Int) * 1099511627776 = (82130804935 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G011082F02AtanRatio) = q11EdgeS005G011082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G011082F02AtanH0 : Rat := ((969065734432510595637778963058680520685214111467125123053760569425859586547738646813868892948909682791135104114762578213 : Rat) / (385 * 2 ^ 390))
def q11EdgeS005G011082F02AtanH1 : Rat := ((3201612605210811238119370887277754640720865063568513932581221559520227042603774206039933781867529 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS005G011082F02AtanH2 : Rat := ((2117302313692579632961639525023364776883224807889350068127061817134671893 : Rat) / (385 * 2 ^ 234))
def q11EdgeS005G011082F02AtanH3 : Rat := ((1000441744817422971903192638337703620241996154295 : Rat) / (77 * 2 ^ 156))
def q11EdgeS005G011082F02AtanH4 : Rat := ((3309368698422240023267183 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G011082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G011082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G011082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G011082F02AtanP1 : Rat := ((1686367279776689686089 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G011082F02AtanP2 : Rat := ((2843834602301431986717789032139029360115921 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G011082F02AtanP3 : Rat := ((4795749622417890001795377397743361672523986667262548218141122969 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G011082F02AtanP4 : Rat := ((8087395245246943832046166959682756881471741732720071038151913847731186444894557678241 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G011082F02AtanP5 : Rat := ((13638318720206022827422047552378465579897710582494283132005381058772851517607426018504518576056506955689449 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G011082F02AtanP6 : Rat := ((22999214440921334520470153006750681312741720509904633459422770373875259856415768109785187610956931823175987338079554176379374961 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G011082F02AtanH6_exact : hsum (-q11EdgeS005G011082F02AtanDown ^ 2) 6 0 = q11EdgeS005G011082F02AtanH6 := by
  have hBridge1 : q11EdgeS005G011082F02AtanDown = N3.frac (41065402467) (549755813888) := by simp only [q11EdgeS005G011082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41065402467 : Int) * (41065402467 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1686367279776689686089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G011082F02AtanDown * q11EdgeS005G011082F02AtanDown) = N3.frac (1686367279776689686089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082F02AtanDown ^ 2) = (q11EdgeS005G011082F02AtanDown * q11EdgeS005G011082F02AtanDown) := pow_two q11EdgeS005G011082F02AtanDown
  have hBridge8 : (q11EdgeS005G011082F02AtanDown ^ 2) = N3.frac (1686367279776689686089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G011082F02AtanDown ^ 2)) = N3.frac (-1686367279776689686089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1686367279776689686089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G011082F02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G011082F02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G011082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G011082F02AtanH5_exact : hsum (-q11EdgeS005G011082F02AtanDown ^ 2) 5 1 = q11EdgeS005G011082F02AtanH5 := by
  have hBridge1 : q11EdgeS005G011082F02AtanDown = N3.frac (41065402467) (549755813888) := by simp only [q11EdgeS005G011082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41065402467 : Int) * (41065402467 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1686367279776689686089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G011082F02AtanDown * q11EdgeS005G011082F02AtanDown) = N3.frac (1686367279776689686089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082F02AtanDown ^ 2) = (q11EdgeS005G011082F02AtanDown * q11EdgeS005G011082F02AtanDown) := pow_two q11EdgeS005G011082F02AtanDown
  have hBridge8 : (q11EdgeS005G011082F02AtanDown ^ 2) = N3.frac (1686367279776689686089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G011082F02AtanDown ^ 2)) = N3.frac (-1686367279776689686089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1686367279776689686089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G011082F02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G011082F02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G011082F02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G011082F02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-1686367279776689686089 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G011082F02AtanDown ^ 2)) * q11EdgeS005G011082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G011082F02AtanDown ^ 2)) * q11EdgeS005G011082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G011082F02AtanDown ^ 2)) * q11EdgeS005G011082F02AtanH6)) = q11EdgeS005G011082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G011082F02AtanDown ^ 2) 5 0 q11EdgeS005G011082F02AtanH6 q11EdgeS005G011082F02AtanH5 q11EdgeS005G011082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e01f28065988bf8a : q11EdgeS005G011082F02AtanH4 = N3.frac (3309368698422240023267183) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G011082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082F02AtanH4_exact : hsum (-q11EdgeS005G011082F02AtanDown ^ 2) 4 2 = q11EdgeS005G011082F02AtanH4 := by
  have hBridge1 : q11EdgeS005G011082F02AtanDown = N3.frac (41065402467) (549755813888) := by simp only [q11EdgeS005G011082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41065402467 : Int) * (41065402467 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1686367279776689686089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G011082F02AtanDown * q11EdgeS005G011082F02AtanDown) = N3.frac (1686367279776689686089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082F02AtanDown ^ 2) = (q11EdgeS005G011082F02AtanDown * q11EdgeS005G011082F02AtanDown) := pow_two q11EdgeS005G011082F02AtanDown
  have hBridge8 : (q11EdgeS005G011082F02AtanDown ^ 2) = N3.frac (1686367279776689686089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G011082F02AtanDown ^ 2)) = N3.frac (-1686367279776689686089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1686367279776689686089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G011082F02AtanH4 = N3.frac (3309368698422240023267183) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_e01f28065988bf8a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G011082F02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G011082F02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1686367279776689686089 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1686367279776689686089 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G011082F02AtanDown ^ 2)) * q11EdgeS005G011082F02AtanH5) = N3.frac (-1686367279776689686089) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1686367279776689686089 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3309368698422240023267183 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G011082F02AtanDown ^ 2)) * q11EdgeS005G011082F02AtanH5)) = N3.frac (3309368698422240023267183) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3309368698422240023267183 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3309368698422240023267183 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G011082F02AtanDown ^ 2)) * q11EdgeS005G011082F02AtanH5)) = q11EdgeS005G011082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G011082F02AtanDown ^ 2) 4 1 q11EdgeS005G011082F02AtanH5 q11EdgeS005G011082F02AtanH4 q11EdgeS005G011082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f219960810bf8e13 : q11EdgeS005G011082F02AtanH3 = N3.frac (1000441744817422971903192638337703620241996154295) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G011082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082F02AtanH3_exact : hsum (-q11EdgeS005G011082F02AtanDown ^ 2) 3 3 = q11EdgeS005G011082F02AtanH3 := by
  have hBridge1 : q11EdgeS005G011082F02AtanDown = N3.frac (41065402467) (549755813888) := by simp only [q11EdgeS005G011082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41065402467 : Int) * (41065402467 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1686367279776689686089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G011082F02AtanDown * q11EdgeS005G011082F02AtanDown) = N3.frac (1686367279776689686089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082F02AtanDown ^ 2) = (q11EdgeS005G011082F02AtanDown * q11EdgeS005G011082F02AtanDown) := pow_two q11EdgeS005G011082F02AtanDown
  have hBridge8 : (q11EdgeS005G011082F02AtanDown ^ 2) = N3.frac (1686367279776689686089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G011082F02AtanDown ^ 2)) = N3.frac (-1686367279776689686089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1686367279776689686089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G011082F02AtanH3 = N3.frac (1000441744817422971903192638337703620241996154295) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_f219960810bf8e13
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G011082F02AtanH4 = N3.frac (3309368698422240023267183) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_e01f28065988bf8a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1686367279776689686089 : Int) * (3309368698422240023267183 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-620090121081826337405812022105850824493924143 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G011082F02AtanDown ^ 2)) * q11EdgeS005G011082F02AtanH4) = N3.frac (-620090121081826337405812022105850824493924143) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-620090121081826337405812022105850824493924143 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1000441744817422971903192638337703620241996154295 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G011082F02AtanDown ^ 2)) * q11EdgeS005G011082F02AtanH4)) = N3.frac (1000441744817422971903192638337703620241996154295) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1000441744817422971903192638337703620241996154295 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1000441744817422971903192638337703620241996154295 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G011082F02AtanDown ^ 2)) * q11EdgeS005G011082F02AtanH4)) = q11EdgeS005G011082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G011082F02AtanDown ^ 2) 3 2 q11EdgeS005G011082F02AtanH4 q11EdgeS005G011082F02AtanH3 q11EdgeS005G011082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b94dd2c3a1bb03a8 : q11EdgeS005G011082F02AtanH2 = N3.frac (2117302313692579632961639525023364776883224807889350068127061817134671893) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G011082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082F02AtanH2_exact : hsum (-q11EdgeS005G011082F02AtanDown ^ 2) 2 4 = q11EdgeS005G011082F02AtanH2 := by
  have hBridge1 : q11EdgeS005G011082F02AtanDown = N3.frac (41065402467) (549755813888) := by simp only [q11EdgeS005G011082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41065402467 : Int) * (41065402467 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1686367279776689686089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G011082F02AtanDown * q11EdgeS005G011082F02AtanDown) = N3.frac (1686367279776689686089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082F02AtanDown ^ 2) = (q11EdgeS005G011082F02AtanDown * q11EdgeS005G011082F02AtanDown) := pow_two q11EdgeS005G011082F02AtanDown
  have hBridge8 : (q11EdgeS005G011082F02AtanDown ^ 2) = N3.frac (1686367279776689686089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G011082F02AtanDown ^ 2)) = N3.frac (-1686367279776689686089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1686367279776689686089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G011082F02AtanH2 = N3.frac (2117302313692579632961639525023364776883224807889350068127061817134671893) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_b94dd2c3a1bb03a8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G011082F02AtanH3 = N3.frac (1000441744817422971903192638337703620241996154295) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_f219960810bf8e13
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1686367279776689686089 : Int) * (1000441744817422971903192638337703620241996154295 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-1687112223782802713653056111591812494343351107825798172599128759102255 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G011082F02AtanDown ^ 2)) * q11EdgeS005G011082F02AtanH3) = N3.frac (-1687112223782802713653056111591812494343351107825798172599128759102255) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-1687112223782802713653056111591812494343351107825798172599128759102255 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2117302313692579632961639525023364776883224807889350068127061817134671893 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G011082F02AtanDown ^ 2)) * q11EdgeS005G011082F02AtanH3)) = N3.frac (2117302313692579632961639525023364776883224807889350068127061817134671893) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2117302313692579632961639525023364776883224807889350068127061817134671893 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2117302313692579632961639525023364776883224807889350068127061817134671893 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G011082F02AtanDown ^ 2)) * q11EdgeS005G011082F02AtanH3)) = q11EdgeS005G011082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G011082F02AtanDown ^ 2) 2 3 q11EdgeS005G011082F02AtanH3 q11EdgeS005G011082F02AtanH2 q11EdgeS005G011082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_fa4402221c2cef73 : q11EdgeS005G011082F02AtanH1 = N3.frac (3201612605210811238119370887277754640720865063568513932581221559520227042603774206039933781867529) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G011082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082F02AtanH1_exact : hsum (-q11EdgeS005G011082F02AtanDown ^ 2) 1 5 = q11EdgeS005G011082F02AtanH1 := by
  have hBridge1 : q11EdgeS005G011082F02AtanDown = N3.frac (41065402467) (549755813888) := by simp only [q11EdgeS005G011082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41065402467 : Int) * (41065402467 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1686367279776689686089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G011082F02AtanDown * q11EdgeS005G011082F02AtanDown) = N3.frac (1686367279776689686089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082F02AtanDown ^ 2) = (q11EdgeS005G011082F02AtanDown * q11EdgeS005G011082F02AtanDown) := pow_two q11EdgeS005G011082F02AtanDown
  have hBridge8 : (q11EdgeS005G011082F02AtanDown ^ 2) = N3.frac (1686367279776689686089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G011082F02AtanDown ^ 2)) = N3.frac (-1686367279776689686089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1686367279776689686089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G011082F02AtanH1 = N3.frac (3201612605210811238119370887277754640720865063568513932581221559520227042603774206039933781867529) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_fa4402221c2cef73
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G011082F02AtanH2 = N3.frac (2117302313692579632961639525023364776883224807889350068127061817134671893) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_b94dd2c3a1bb03a8
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1686367279776689686089 : Int) * (2117302313692579632961639525023364776883224807889350068127061817134671893 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-3570549343206646827505741838766114710286178168973632407315494497886030623672415381012181396477 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G011082F02AtanDown ^ 2)) * q11EdgeS005G011082F02AtanH2) = N3.frac (-3570549343206646827505741838766114710286178168973632407315494497886030623672415381012181396477) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-3570549343206646827505741838766114710286178168973632407315494497886030623672415381012181396477 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3201612605210811238119370887277754640720865063568513932581221559520227042603774206039933781867529 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G011082F02AtanDown ^ 2)) * q11EdgeS005G011082F02AtanH2)) = N3.frac (3201612605210811238119370887277754640720865063568513932581221559520227042603774206039933781867529) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3201612605210811238119370887277754640720865063568513932581221559520227042603774206039933781867529 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3201612605210811238119370887277754640720865063568513932581221559520227042603774206039933781867529 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G011082F02AtanDown ^ 2)) * q11EdgeS005G011082F02AtanH2)) = q11EdgeS005G011082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G011082F02AtanDown ^ 2) 1 4 q11EdgeS005G011082F02AtanH2 q11EdgeS005G011082F02AtanH1 q11EdgeS005G011082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_fd855a7e719db7e8 : q11EdgeS005G011082F02AtanH0 = N3.frac (969065734432510595637778963058680520685214111467125123053760569425859586547738646813868892948909682791135104114762578213) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G011082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082F02AtanH0_exact : hsum (-q11EdgeS005G011082F02AtanDown ^ 2) 0 6 = q11EdgeS005G011082F02AtanH0 := by
  have hBridge1 : q11EdgeS005G011082F02AtanDown = N3.frac (41065402467) (549755813888) := by simp only [q11EdgeS005G011082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41065402467 : Int) * (41065402467 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1686367279776689686089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G011082F02AtanDown * q11EdgeS005G011082F02AtanDown) = N3.frac (1686367279776689686089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082F02AtanDown ^ 2) = (q11EdgeS005G011082F02AtanDown * q11EdgeS005G011082F02AtanDown) := pow_two q11EdgeS005G011082F02AtanDown
  have hBridge8 : (q11EdgeS005G011082F02AtanDown ^ 2) = N3.frac (1686367279776689686089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G011082F02AtanDown ^ 2)) = N3.frac (-1686367279776689686089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1686367279776689686089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G011082F02AtanH0 = N3.frac (969065734432510595637778963058680520685214111467125123053760569425859586547738646813868892948909682791135104114762578213) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_fd855a7e719db7e8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G011082F02AtanH1 = N3.frac (3201612605210811238119370887277754640720865063568513932581221559520227042603774206039933781867529) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_fa4402221c2cef73
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1686367279776689686089 : Int) * (3201612605210811238119370887277754640720865063568513932581221559520227042603774206039933781867529 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-1799698246649372152776585008858123471950664157143482844485380054754997901952622651378627571454638598340209566397368027 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G011082F02AtanDown ^ 2)) * q11EdgeS005G011082F02AtanH1) = N3.frac (-1799698246649372152776585008858123471950664157143482844485380054754997901952622651378627571454638598340209566397368027) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-1799698246649372152776585008858123471950664157143482844485380054754997901952622651378627571454638598340209566397368027 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (969065734432510595637778963058680520685214111467125123053760569425859586547738646813868892948909682791135104114762578213 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G011082F02AtanDown ^ 2)) * q11EdgeS005G011082F02AtanH1)) = N3.frac (969065734432510595637778963058680520685214111467125123053760569425859586547738646813868892948909682791135104114762578213) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (969065734432510595637778963058680520685214111467125123053760569425859586547738646813868892948909682791135104114762578213 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (969065734432510595637778963058680520685214111467125123053760569425859586547738646813868892948909682791135104114762578213 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G011082F02AtanDown ^ 2)) * q11EdgeS005G011082F02AtanH1)) = q11EdgeS005G011082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G011082F02AtanDown ^ 2) 0 5 q11EdgeS005G011082F02AtanH1 q11EdgeS005G011082F02AtanH0 q11EdgeS005G011082F02AtanH1_exact hBridge33
theorem q11EdgeS005G011082F02AtanP0_exact : (q11EdgeS005G011082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G011082F02AtanP0 := by
  have hBridge1 : q11EdgeS005G011082F02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G011082F02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G011082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_79de1da1c974c784 : q11EdgeS005G011082F02AtanP1 = N3.frac (1686367279776689686089) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G011082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082F02AtanP1_exact : (q11EdgeS005G011082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G011082F02AtanP1 := by
  have hBridge1 : q11EdgeS005G011082F02AtanP1 = N3.frac (1686367279776689686089) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_79de1da1c974c784
  have hBridge2 : q11EdgeS005G011082F02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G011082F02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G011082F02AtanDown = N3.frac (41065402467) (549755813888) := by simp only [q11EdgeS005G011082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (41065402467 : Int) * (41065402467 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1686367279776689686089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G011082F02AtanDown * q11EdgeS005G011082F02AtanDown) = N3.frac (1686367279776689686089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082F02AtanDown ^ 2) = (q11EdgeS005G011082F02AtanDown * q11EdgeS005G011082F02AtanDown) := pow_two q11EdgeS005G011082F02AtanDown
  have hBridge10 : (q11EdgeS005G011082F02AtanDown ^ 2) = N3.frac (1686367279776689686089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1686367279776689686089 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1686367279776689686089 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G011082F02AtanP0 * (q11EdgeS005G011082F02AtanDown ^ 2)) = N3.frac (1686367279776689686089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1686367279776689686089 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1686367279776689686089 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G011082F02AtanP0 * (q11EdgeS005G011082F02AtanDown ^ 2)) = q11EdgeS005G011082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082F02AtanDown ^ 2) 0 q11EdgeS005G011082F02AtanP0 q11EdgeS005G011082F02AtanP1 q11EdgeS005G011082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_8d18c2e70158cc80 : q11EdgeS005G011082F02AtanP2 = N3.frac (2843834602301431986717789032139029360115921) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G011082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082F02AtanP2_exact : (q11EdgeS005G011082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G011082F02AtanP2 := by
  have hBridge1 : q11EdgeS005G011082F02AtanP2 = N3.frac (2843834602301431986717789032139029360115921) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_8d18c2e70158cc80
  have hBridge2 : q11EdgeS005G011082F02AtanP1 = N3.frac (1686367279776689686089) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_79de1da1c974c784
  have hBridge3 : q11EdgeS005G011082F02AtanDown = N3.frac (41065402467) (549755813888) := by simp only [q11EdgeS005G011082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (41065402467 : Int) * (41065402467 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1686367279776689686089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G011082F02AtanDown * q11EdgeS005G011082F02AtanDown) = N3.frac (1686367279776689686089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082F02AtanDown ^ 2) = (q11EdgeS005G011082F02AtanDown * q11EdgeS005G011082F02AtanDown) := pow_two q11EdgeS005G011082F02AtanDown
  have hBridge10 : (q11EdgeS005G011082F02AtanDown ^ 2) = N3.frac (1686367279776689686089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1686367279776689686089 : Int) * (1686367279776689686089 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (2843834602301431986717789032139029360115921 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G011082F02AtanP1 * (q11EdgeS005G011082F02AtanDown ^ 2)) = N3.frac (2843834602301431986717789032139029360115921) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2843834602301431986717789032139029360115921 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (2843834602301431986717789032139029360115921 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G011082F02AtanP1 * (q11EdgeS005G011082F02AtanDown ^ 2)) = q11EdgeS005G011082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082F02AtanDown ^ 2) 1 q11EdgeS005G011082F02AtanP1 q11EdgeS005G011082F02AtanP2 q11EdgeS005G011082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_8fe39a6bc31020c4 : q11EdgeS005G011082F02AtanP3 = N3.frac (4795749622417890001795377397743361672523986667262548218141122969) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G011082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082F02AtanP3_exact : (q11EdgeS005G011082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G011082F02AtanP3 := by
  have hBridge1 : q11EdgeS005G011082F02AtanP3 = N3.frac (4795749622417890001795377397743361672523986667262548218141122969) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_8fe39a6bc31020c4
  have hBridge2 : q11EdgeS005G011082F02AtanP2 = N3.frac (2843834602301431986717789032139029360115921) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_8d18c2e70158cc80
  have hBridge3 : q11EdgeS005G011082F02AtanDown = N3.frac (41065402467) (549755813888) := by simp only [q11EdgeS005G011082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (41065402467 : Int) * (41065402467 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1686367279776689686089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G011082F02AtanDown * q11EdgeS005G011082F02AtanDown) = N3.frac (1686367279776689686089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082F02AtanDown ^ 2) = (q11EdgeS005G011082F02AtanDown * q11EdgeS005G011082F02AtanDown) := pow_two q11EdgeS005G011082F02AtanDown
  have hBridge10 : (q11EdgeS005G011082F02AtanDown ^ 2) = N3.frac (1686367279776689686089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2843834602301431986717789032139029360115921 : Int) * (1686367279776689686089 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (4795749622417890001795377397743361672523986667262548218141122969 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G011082F02AtanP2 * (q11EdgeS005G011082F02AtanDown ^ 2)) = N3.frac (4795749622417890001795377397743361672523986667262548218141122969) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4795749622417890001795377397743361672523986667262548218141122969 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (4795749622417890001795377397743361672523986667262548218141122969 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G011082F02AtanP2 * (q11EdgeS005G011082F02AtanDown ^ 2)) = q11EdgeS005G011082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082F02AtanDown ^ 2) 2 q11EdgeS005G011082F02AtanP2 q11EdgeS005G011082F02AtanP3 q11EdgeS005G011082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_5f9d5d5017a3887a : q11EdgeS005G011082F02AtanP4 = N3.frac (8087395245246943832046166959682756881471741732720071038151913847731186444894557678241) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G011082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082F02AtanP4_exact : (q11EdgeS005G011082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G011082F02AtanP4 := by
  have hBridge1 : q11EdgeS005G011082F02AtanP4 = N3.frac (8087395245246943832046166959682756881471741732720071038151913847731186444894557678241) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_5f9d5d5017a3887a
  have hBridge2 : q11EdgeS005G011082F02AtanP3 = N3.frac (4795749622417890001795377397743361672523986667262548218141122969) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_8fe39a6bc31020c4
  have hBridge3 : q11EdgeS005G011082F02AtanDown = N3.frac (41065402467) (549755813888) := by simp only [q11EdgeS005G011082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (41065402467 : Int) * (41065402467 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1686367279776689686089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G011082F02AtanDown * q11EdgeS005G011082F02AtanDown) = N3.frac (1686367279776689686089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082F02AtanDown ^ 2) = (q11EdgeS005G011082F02AtanDown * q11EdgeS005G011082F02AtanDown) := pow_two q11EdgeS005G011082F02AtanDown
  have hBridge10 : (q11EdgeS005G011082F02AtanDown ^ 2) = N3.frac (1686367279776689686089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4795749622417890001795377397743361672523986667262548218141122969 : Int) * (1686367279776689686089 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (8087395245246943832046166959682756881471741732720071038151913847731186444894557678241 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G011082F02AtanP3 * (q11EdgeS005G011082F02AtanDown ^ 2)) = N3.frac (8087395245246943832046166959682756881471741732720071038151913847731186444894557678241) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8087395245246943832046166959682756881471741732720071038151913847731186444894557678241 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (8087395245246943832046166959682756881471741732720071038151913847731186444894557678241 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G011082F02AtanP3 * (q11EdgeS005G011082F02AtanDown ^ 2)) = q11EdgeS005G011082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082F02AtanDown ^ 2) 3 q11EdgeS005G011082F02AtanP3 q11EdgeS005G011082F02AtanP4 q11EdgeS005G011082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_946206f1d08be239 : q11EdgeS005G011082F02AtanP5 = N3.frac (13638318720206022827422047552378465579897710582494283132005381058772851517607426018504518576056506955689449) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G011082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082F02AtanP5_exact : (q11EdgeS005G011082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G011082F02AtanP5 := by
  have hBridge1 : q11EdgeS005G011082F02AtanP5 = N3.frac (13638318720206022827422047552378465579897710582494283132005381058772851517607426018504518576056506955689449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_946206f1d08be239
  have hBridge2 : q11EdgeS005G011082F02AtanP4 = N3.frac (8087395245246943832046166959682756881471741732720071038151913847731186444894557678241) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_5f9d5d5017a3887a
  have hBridge3 : q11EdgeS005G011082F02AtanDown = N3.frac (41065402467) (549755813888) := by simp only [q11EdgeS005G011082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (41065402467 : Int) * (41065402467 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1686367279776689686089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G011082F02AtanDown * q11EdgeS005G011082F02AtanDown) = N3.frac (1686367279776689686089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082F02AtanDown ^ 2) = (q11EdgeS005G011082F02AtanDown * q11EdgeS005G011082F02AtanDown) := pow_two q11EdgeS005G011082F02AtanDown
  have hBridge10 : (q11EdgeS005G011082F02AtanDown ^ 2) = N3.frac (1686367279776689686089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8087395245246943832046166959682756881471741732720071038151913847731186444894557678241 : Int) * (1686367279776689686089 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (13638318720206022827422047552378465579897710582494283132005381058772851517607426018504518576056506955689449 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G011082F02AtanP4 * (q11EdgeS005G011082F02AtanDown ^ 2)) = N3.frac (13638318720206022827422047552378465579897710582494283132005381058772851517607426018504518576056506955689449) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13638318720206022827422047552378465579897710582494283132005381058772851517607426018504518576056506955689449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (13638318720206022827422047552378465579897710582494283132005381058772851517607426018504518576056506955689449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G011082F02AtanP4 * (q11EdgeS005G011082F02AtanDown ^ 2)) = q11EdgeS005G011082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082F02AtanDown ^ 2) 4 q11EdgeS005G011082F02AtanP4 q11EdgeS005G011082F02AtanP5 q11EdgeS005G011082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_13e4d8e6e375e1be : q11EdgeS005G011082F02AtanP6 = N3.frac (22999214440921334520470153006750681312741720509904633459422770373875259856415768109785187610956931823175987338079554176379374961) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G011082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082F02AtanP6_exact : (q11EdgeS005G011082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G011082F02AtanP6 := by
  have hBridge1 : q11EdgeS005G011082F02AtanP6 = N3.frac (22999214440921334520470153006750681312741720509904633459422770373875259856415768109785187610956931823175987338079554176379374961) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_13e4d8e6e375e1be
  have hBridge2 : q11EdgeS005G011082F02AtanP5 = N3.frac (13638318720206022827422047552378465579897710582494283132005381058772851517607426018504518576056506955689449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_946206f1d08be239
  have hBridge3 : q11EdgeS005G011082F02AtanDown = N3.frac (41065402467) (549755813888) := by simp only [q11EdgeS005G011082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (41065402467 : Int) * (41065402467 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1686367279776689686089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G011082F02AtanDown * q11EdgeS005G011082F02AtanDown) = N3.frac (1686367279776689686089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082F02AtanDown ^ 2) = (q11EdgeS005G011082F02AtanDown * q11EdgeS005G011082F02AtanDown) := pow_two q11EdgeS005G011082F02AtanDown
  have hBridge10 : (q11EdgeS005G011082F02AtanDown ^ 2) = N3.frac (1686367279776689686089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13638318720206022827422047552378465579897710582494283132005381058772851517607426018504518576056506955689449 : Int) * (1686367279776689686089 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (22999214440921334520470153006750681312741720509904633459422770373875259856415768109785187610956931823175987338079554176379374961 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G011082F02AtanP5 * (q11EdgeS005G011082F02AtanDown ^ 2)) = N3.frac (22999214440921334520470153006750681312741720509904633459422770373875259856415768109785187610956931823175987338079554176379374961) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (22999214440921334520470153006750681312741720509904633459422770373875259856415768109785187610956931823175987338079554176379374961 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (22999214440921334520470153006750681312741720509904633459422770373875259856415768109785187610956931823175987338079554176379374961 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G011082F02AtanP5 * (q11EdgeS005G011082F02AtanDown ^ 2)) = q11EdgeS005G011082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082F02AtanDown ^ 2) 5 q11EdgeS005G011082F02AtanP5 q11EdgeS005G011082F02AtanP6 q11EdgeS005G011082F02AtanP5_exact hBridge19
def q11EdgeS005G011082F02AtanSeries : QI := ⟨((156355202046543378871425006184966907355932257400642714303210373502270225988945701936819513977500970708610703080314877765455097119949684130971528820833267917 : Rat) / (5005 * 2 ^ 507)), ((156355202048451375584385929168062893160693266068695206251258026893189735435499295717245444415532430406740796997420514770937887476164331213308929293181898547 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS005G011082F02AtanShifted : QI := ⟨((63904893131541044214781798288977331188269706424687982711592262016084104374600600271325442921645908391519886966269222870508851522711964872495478445971763853765320112649533 : Rat) / (477313995361328125 * 2 ^ 507)), ((63904893131723004961275619709759530519550558586362840632219836222595942095473741116103517639042534016349267976420224942266843165363866809037998049588072320334397487663811 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS005G011082F02AtanPositive : QI := ⟨((250241333247135731610623368840932180322048736307462118106492489171726664704991504823140812163744566562625840883142669675927455004391614085698109968785068740639519066862909 : Rat) / (477313995361328125 * 2 ^ 507)), ((250241333247317692358117148757351598284885741693784323058177454335296945984907850825226085956519939510892158344226969495887362409620324991686499467970966830757907311053507 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS005G011082F02AtanValue : QI := ⟨((687886689437 : Rat) / 549755813888), ((343943344719 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_890f9ff2174c750b : q11EdgeS005G011082F02AtanSeries.lo = N3.frac (156355202046543378871425006184966907355932257400642714303210373502270225988945701936819513977500970708610703080314877765455097119949684130971528820833267917) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G011082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_17cb03a709d2dd01 : q11EdgeS005G011082F02AtanSeries.hi = N3.frac (156355202048451375584385929168062893160693266068695206251258026893189735435499295717245444415532430406740796997420514770937887476164331213308929293181898547) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G011082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082F02AtanSeries_exact : atser q11EdgeS005G011082F02AtanRatio = q11EdgeS005G011082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G011082F02AtanRatio q11EdgeS005G011082F02AtanDown q11EdgeS005G011082F02AtanUp q11EdgeS005G011082F02AtanH0 q11EdgeS005G011082F02AtanP6 q11EdgeS005G011082F02AtanSeries
    q11EdgeS005G011082F02AtanDown_exact q11EdgeS005G011082F02AtanUp_exact q11EdgeS005G011082F02AtanH0_exact q11EdgeS005G011082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G011082F02AtanDown = N3.frac (41065402467) (549755813888) := by simp only [q11EdgeS005G011082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G011082F02AtanUp = N3.frac (82130804935) (1099511627776) := by simp only [q11EdgeS005G011082F02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G011082F02AtanH0 = N3.frac (969065734432510595637778963058680520685214111467125123053760569425859586547738646813868892948909682791135104114762578213) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_fd855a7e719db7e8
  have hBridge7 : q11EdgeS005G011082F02AtanP6 = N3.frac (22999214440921334520470153006750681312741720509904633459422770373875259856415768109785187610956931823175987338079554176379374961) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_13e4d8e6e375e1be
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 549755813888 ≤ (41065402467 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G011082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (41065402467 : Int) * (969065734432510595637778963058680520685214111467125123053760569425859586547738646813868892948909682791135104114762578213 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (39795074401449987459107287667990640919911436103465293017649577861328019039013106640141493326318714592651266950244673030467410651471 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G011082F02AtanDown * q11EdgeS005G011082F02AtanH0) = N3.frac (39795074401449987459107287667990640919911436103465293017649577861328019039013106640141493326318714592651266950244673030467410651471) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (41065402467 : Int) * (22999214440921334520470153006750681312741720509904633459422770373875259856415768109785187610956931823175987338079554176379374961 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (944471997441272996369847283283286896034194647961262232799310578907311608457922149513272570159048624322201998208332887116949737651367428787 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G011082F02AtanDown * q11EdgeS005G011082F02AtanP6) = N3.frac (944471997441272996369847283283286896034194647961262232799310578907311608457922149513272570159048624322201998208332887116949737651367428787) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (944471997441272996369847283283286896034194647961262232799310578907311608457922149513272570159048624322201998208332887116949737651367428787 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (944471997441272996369847283283286896034194647961262232799310578907311608457922149513272570159048624322201998208332887116949737651367428787 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G011082F02AtanDown * q11EdgeS005G011082F02AtanP6) / (13 : Rat)) = N3.frac (944471997441272996369847283283286896034194647961262232799310578907311608457922149513272570159048624322201998208332887116949737651367428787) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((39795074401449987459107287667990640919911436103465293017649577861328019039013106640141493326318714592651266950244673030467410651471 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (944471997441272996369847283283286896034194647961262232799310578907311608457922149513272570159048624322201998208332887116949737651367428787 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (156355202046543378871425006184966907355932257400642714303210373502270225988945701936819513977500970708610703080314877765455097119949684130971528820833267917 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G011082F02AtanDown * q11EdgeS005G011082F02AtanH0) - ((q11EdgeS005G011082F02AtanDown * q11EdgeS005G011082F02AtanP6) / (13 : Rat))) = N3.frac (156355202046543378871425006184966907355932257400642714303210373502270225988945701936819513977500970708610703080314877765455097119949684130971528820833267917) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((39795074401449987459107287667990640919911436103465293017649577861328019039013106640141493326318714592651266950244673030467410651471 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (944471997441272996369847283283286896034194647961262232799310578907311608457922149513272570159048624322201998208332887116949737651367428787 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (156355202046544106114863035965174112138340385531552660633089303674189481458091460566758026577556095928489725547755605860993717536272764182269520373753433907 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G011082F02AtanDown * q11EdgeS005G011082F02AtanH0) + ((q11EdgeS005G011082F02AtanDown * q11EdgeS005G011082F02AtanP6) / (13 : Rat))) = N3.frac (156355202046544106114863035965174112138340385531552660633089303674189481458091460566758026577556095928489725547755605860993717536272764182269520373753433907) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((82130804935 : Int) * 549755813888 - (41065402467 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge43 : (q11EdgeS005G011082F02AtanUp - q11EdgeS005G011082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((156355202046544106114863035965174112138340385531552660633089303674189481458091460566758026577556095928489725547755605860993717536272764182269520373753433907 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (156355202048451375584385929168062893160693266068695206251258026893189735435499295717245444415532430406740796997420514770937887476164331213308929293181898547 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G011082F02AtanDown * q11EdgeS005G011082F02AtanH0) + ((q11EdgeS005G011082F02AtanDown * q11EdgeS005G011082F02AtanP6) / (13 : Rat))) + (q11EdgeS005G011082F02AtanUp - q11EdgeS005G011082F02AtanDown)) = N3.frac (156355202048451375584385929168062893160693266068695206251258026893189735435499295717245444415532430406740796997420514770937887476164331213308929293181898547) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G011082F02AtanSeries.lo = N3.frac (156355202046543378871425006184966907355932257400642714303210373502270225988945701936819513977500970708610703080314877765455097119949684130971528820833267917) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_890f9ff2174c750b
  have hBridge52 : q11EdgeS005G011082F02AtanSeries.hi = N3.frac (156355202048451375584385929168062893160693266068695206251258026893189735435499295717245444415532430406740796997420514770937887476164331213308929293181898547) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_17cb03a709d2dd01
  have hInt53 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (156355202046543378871425006184966907355932257400642714303210373502270225988945701936819513977500970708610703080314877765455097119949684130971528820833267917 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (156355202046543378871425006184966907355932257400642714303210373502270225988945701936819513977500970708610703080314877765455097119949684130971528820833267917 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G011082F02AtanDown * q11EdgeS005G011082F02AtanH0) - ((q11EdgeS005G011082F02AtanDown * q11EdgeS005G011082F02AtanP6) / (13 : Rat))) = q11EdgeS005G011082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (156355202048451375584385929168062893160693266068695206251258026893189735435499295717245444415532430406740796997420514770937887476164331213308929293181898547 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (156355202048451375584385929168062893160693266068695206251258026893189735435499295717245444415532430406740796997420514770937887476164331213308929293181898547 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G011082F02AtanDown * q11EdgeS005G011082F02AtanH0) + ((q11EdgeS005G011082F02AtanDown * q11EdgeS005G011082F02AtanP6) / (13 : Rat))) + (q11EdgeS005G011082F02AtanUp - q11EdgeS005G011082F02AtanDown)) = q11EdgeS005G011082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_f5d59b9c3c8233b4 : q11EdgeS005G011082F02AtanShifted.lo = N3.frac (63904893131541044214781798288977331188269706424687982711592262016084104374600600271325442921645908391519886966269222870508851522711964872495478445971763853765320112649533) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G011082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_08a8ea091bf63d58 : q11EdgeS005G011082F02AtanShifted.hi = N3.frac (63904893131723004961275619709759530519550558586362840632219836222595942095473741116103517639042534016349267976420224942266843165363866809037998049588072320334397487663811) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G011082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082F02AtanShifted_exact : atanS q11EdgeS005G011082F02AtanReduced = q11EdgeS005G011082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G011082F02AtanReduced q11EdgeS005G011082F02AtanRatio q11EdgeS005G011082F02AtanIndex q11EdgeS005G011082F02AtanSeries q11EdgeS005G011082F02AtanShifted
    q11EdgeS005G011082F02AtanIndex_exact q11EdgeS005G011082F02AtanRatio_exact q11EdgeS005G011082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G011082F02AtanSeries.lo = N3.frac (156355202046543378871425006184966907355932257400642714303210373502270225988945701936819513977500970708610703080314877765455097119949684130971528820833267917) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_890f9ff2174c750b
  have hBridge9 : q11EdgeS005G011082F02AtanSeries.hi = N3.frac (156355202048451375584385929168062893160693266068695206251258026893189735435499295717245444415532430406740796997420514770937887476164331213308929293181898547) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_17cb03a709d2dd01
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (156355202046543378871425006184966907355932257400642714303210373502270225988945701936819513977500970708610703080314877765455097119949684130971528820833267917 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (63904893131541044214781798288977331188269706424687982711592262016084104374600600271325442921645908391519886966269222870508851522711964872495478445971763853765320112649533 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G011082F02AtanSeries.lo) = N3.frac (63904893131541044214781798288977331188269706424687982711592262016084104374600600271325442921645908391519886966269222870508851522711964872495478445971763853765320112649533) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (156355202048451375584385929168062893160693266068695206251258026893189735435499295717245444415532430406740796997420514770937887476164331213308929293181898547 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (63904893131723004961275619709759530519550558586362840632219836222595942095473741116103517639042534016349267976420224942266843165363866809037998049588072320334397487663811 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G011082F02AtanSeries.hi) = N3.frac (63904893131723004961275619709759530519550558586362840632219836222595942095473741116103517639042534016349267976420224942266843165363866809037998049588072320334397487663811) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G011082F02AtanShifted.lo = N3.frac (63904893131541044214781798288977331188269706424687982711592262016084104374600600271325442921645908391519886966269222870508851522711964872495478445971763853765320112649533) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f5d59b9c3c8233b4
  have hBridge21 : q11EdgeS005G011082F02AtanShifted.hi = N3.frac (63904893131723004961275619709759530519550558586362840632219836222595942095473741116103517639042534016349267976420224942266843165363866809037998049588072320334397487663811) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_08a8ea091bf63d58
  have hInt22 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (63904893131541044214781798288977331188269706424687982711592262016084104374600600271325442921645908391519886966269222870508851522711964872495478445971763853765320112649533 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (63904893131541044214781798288977331188269706424687982711592262016084104374600600271325442921645908391519886966269222870508851522711964872495478445971763853765320112649533 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G011082F02AtanSeries.lo) = q11EdgeS005G011082F02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (63904893131723004961275619709759530519550558586362840632219836222595942095473741116103517639042534016349267976420224942266843165363866809037998049588072320334397487663811 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (63904893131723004961275619709759530519550558586362840632219836222595942095473741116103517639042534016349267976420224942266843165363866809037998049588072320334397487663811 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G011082F02AtanSeries.hi) = q11EdgeS005G011082F02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G011082F02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_a07a60c4201e94f2 : q11EdgeS005G011082F02AtanPositive.lo = N3.frac (250241333247135731610623368840932180322048736307462118106492489171726664704991504823140812163744566562625840883142669675927455004391614085698109968785068740639519066862909) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G011082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2a12c2652dd31c58 : q11EdgeS005G011082F02AtanPositive.hi = N3.frac (250241333247317692358117148757351598284885741693784323058177454335296945984907850825226085956519939510892158344226969495887362409620324991686499467970966830757907311053507) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G011082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082F02AtanPositive_exact : atanP q11EdgeS005G011082F02AtanMagnitude = q11EdgeS005G011082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G011082F02AtanMagnitude q11EdgeS005G011082F02AtanReduced q11EdgeS005G011082F02AtanShifted q11EdgeS005G011082F02AtanPositive
    q11EdgeS005G011082F02AtanReduced_exact q11EdgeS005G011082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G011082F02AtanMagnitude = N3.frac (2570418183070702642349) (850490831612500000000) := by simp only [q11EdgeS005G011082F02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (850490831612500000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 850490831612500000000 < (2570418183070702642349 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G011082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G011082F02AtanShifted.lo = N3.frac (63904893131541044214781798288977331188269706424687982711592262016084104374600600271325442921645908391519886966269222870508851522711964872495478445971763853765320112649533) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f5d59b9c3c8233b4
  have hBridge24 : q11EdgeS005G011082F02AtanShifted.hi = N3.frac (63904893131723004961275619709759530519550558586362840632219836222595942095473741116103517639042534016349267976420224942266843165363866809037998049588072320334397487663811) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_08a8ea091bf63d58
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (63904893131723004961275619709759530519550558586362840632219836222595942095473741116103517639042534016349267976420224942266843165363866809037998049588072320334397487663811 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (250241333247135731610623368840932180322048736307462118106492489171726664704991504823140812163744566562625840883142669675927455004391614085698109968785068740639519066862909 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G011082F02AtanShifted.hi) = N3.frac (250241333247135731610623368840932180322048736307462118106492489171726664704991504823140812163744566562625840883142669675927455004391614085698109968785068740639519066862909) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (63904893131541044214781798288977331188269706424687982711592262016084104374600600271325442921645908391519886966269222870508851522711964872495478445971763853765320112649533 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (250241333247317692358117148757351598284885741693784323058177454335296945984907850825226085956519939510892158344226969495887362409620324991686499467970966830757907311053507 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G011082F02AtanShifted.lo) = N3.frac (250241333247317692358117148757351598284885741693784323058177454335296945984907850825226085956519939510892158344226969495887362409620324991686499467970966830757907311053507) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G011082F02AtanPositive.lo = N3.frac (250241333247135731610623368840932180322048736307462118106492489171726664704991504823140812163744566562625840883142669675927455004391614085698109968785068740639519066862909) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a07a60c4201e94f2
  have hBridge46 : q11EdgeS005G011082F02AtanPositive.hi = N3.frac (250241333247317692358117148757351598284885741693784323058177454335296945984907850825226085956519939510892158344226969495887362409620324991686499467970966830757907311053507) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2a12c2652dd31c58
  have hInt47 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (250241333247135731610623368840932180322048736307462118106492489171726664704991504823140812163744566562625840883142669675927455004391614085698109968785068740639519066862909 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (250241333247135731610623368840932180322048736307462118106492489171726664704991504823140812163744566562625840883142669675927455004391614085698109968785068740639519066862909 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G011082F02AtanShifted.hi) = q11EdgeS005G011082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (250241333247317692358117148757351598284885741693784323058177454335296945984907850825226085956519939510892158344226969495887362409620324991686499467970966830757907311053507 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (250241333247317692358117148757351598284885741693784323058177454335296945984907850825226085956519939510892158344226969495887362409620324991686499467970966830757907311053507 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G011082F02AtanShifted.lo) = q11EdgeS005G011082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G011082F02AtanValue_exact : atanI q11EdgeS005G011082F02AtanArgument = q11EdgeS005G011082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G011082F02AtanArgument q11EdgeS005G011082F02AtanMagnitude q11EdgeS005G011082F02AtanPositive q11EdgeS005G011082F02AtanValue
    q11EdgeS005G011082F02AtanMagnitude_exact q11EdgeS005G011082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G011082F02AtanArgument = N3.frac (2570418183070702642349) (850490831612500000000) := by simp only [q11EdgeS005G011082F02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (850490831612500000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 850490831612500000000 ≤ (2570418183070702642349 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G011082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G011082F02AtanPositive.lo = N3.frac (250241333247135731610623368840932180322048736307462118106492489171726664704991504823140812163744566562625840883142669675927455004391614085698109968785068740639519066862909) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a07a60c4201e94f2
  have hBridge10 : q11EdgeS005G011082F02AtanPositive.hi = N3.frac (250241333247317692358117148757351598284885741693784323058177454335296945984907850825226085956519939510892158344226969495887362409620324991686499467970966830757907311053507) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2a12c2652dd31c58
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1375773378874 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) ≤ (250241333247135731610623368840932180322048736307462118106492489171726664704991504823140812163744566562625840883142669675927455004391614085698109968785068740639519066862909 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 79023063314077980607899603540767159999958071467824119261646478571011009479751023874098264899258018221598764346419719973252993528919844921614746291875972440225656428560384 rfl
  have hInt13 : (250241333247135731610623368840932180322048736307462118106492489171726664704991504823140812163744566562625840883142669675927455004391614085698109968785068740639519066862909 : Int) * 1099511627776 < ((1375773378874 : Int)+1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 120968635813365745703331041388702246211520119943864592546994552890428805595998440813289025287401531418784388168942073915920985584998079788247427543388027559774343571439615 rfl
  have hBridge14 : (rdn q11EdgeS005G011082F02AtanPositive.lo) = N3.frac (1375773378874) 1099511627776 := root129_rdn_cert (1375773378874 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1375773378876 : Int)-1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) < (250241333247317692358117148757351598284885741693784323058177454335296945984907850825226085956519939510892158344226969495887362409620324991686499467970966830757907311053507 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 79099321854857922634080432464707421072887172496758888396019512968573484266810837439794593786373417371185640832399452265335396228419764618344808347130571359772639003410431 rfl
  have hInt17 : (250241333247317692358117148757351598284885741693784323058177454335296945984907850825226085956519939510892158344226969495887362409620324991686499467970966830757907311053507 : Int) * 1099511627776 ≤ (1375773378876 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 120892377272585803677150212464761985138591018914929823412621518492866330808938627247592696400286132269197511682962341623838582885498160091517365488133428640227360996589568 rfl
  have hBridge18 : (rup q11EdgeS005G011082F02AtanPositive.hi) = N3.frac (1375773378876) 1099511627776 := root129_rup_cert (1375773378876 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G011082F02AtanValue.lo = N3.frac (687886689437) (549755813888) := by simp only [q11EdgeS005G011082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G011082F02AtanValue.hi = N3.frac (343943344719) (274877906944) := by simp only [q11EdgeS005G011082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1375773378874 : Int) * 549755813888 = (687886689437 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G011082F02AtanPositive.lo) = q11EdgeS005G011082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1375773378876 : Int) * 274877906944 = (343943344719 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G011082F02AtanPositive.hi) = q11EdgeS005G011082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G011082F02 : EV := ⟨⟨((2596230405179 : Rat) / 1099511627776), ((649057601297 : Rat) / 274877906944)⟩, ⟨((175719611873 : Rat) / 137438953472), ((2811513789971 : Rat) / 2199023255552)⟩, ⟨((687886689437 : Rat) / 549755813888), ((343943344719 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS005G011082F02AtU_exact : edge q11EdgeS005G011082F02U q11EdgeS005G011082Y = q11EdgeS005G011082F02 := by
  refine q11Edge082_exact q11EdgeS005G011082F02U q11EdgeS005G011082Y q11EdgeS005G011082F02LogArgument q11EdgeS005G011082F02AtanArgument q11EdgeS005G011082F02LogValue q11EdgeS005G011082F02AtanValue q11EdgeS005G011082F02
    q11EdgeS005G011082F02LogArgument_exact q11EdgeS005G011082F02AtanArgument_exact q11EdgeS005G011082F02LogValue_exact q11EdgeS005G011082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G011082F02U = N3.frac (2570418183070702642349) (753885727751597005000) := by simp only [q11EdgeS005G011082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 753885727751597005000 ≤ (2570418183070702642349 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G011082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (150777145550319401 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 150777145550319401 ≤ (170098166322500000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G011082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G011082F02LogValue.lo = N3.frac (175719611873) (68719476736) := by simp only [q11EdgeS005G011082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G011082F02LogValue.hi = N3.frac (2811513789971) (1099511627776) := by simp only [q11EdgeS005G011082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (175719611873 : Int) * (137438953472 : Int) = (175719611873 : Int) * 2 * 68719476736 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082F02LogValue.lo) = N3.frac (175719611873) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (2811513789971 : Int) * (2199023255552 : Int) = (2811513789971 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082F02LogValue.hi) = N3.frac (2811513789971) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G011082F02AtanValue.lo = N3.frac (687886689437) (549755813888) := by simp only [q11EdgeS005G011082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G011082F02AtanValue.hi = N3.frac (343943344719) (274877906944) := by simp only [q11EdgeS005G011082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((175719611873 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (38280658401 : Int) * 137438953472 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082F02LogValue.lo) - (1 : Rat)) = N3.frac (38280658401) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (753885727751597005000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (103613265459656599943889551360000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (2570418183070702642349 : Int) * (38280658401 : Int) * (103613265459656599943889551360000 : Int) = (98397300413848649082810145223949 : Int) * 753885727751597005000 * 137438953472 := by decide +kernel
  have hBridge47 : (q11EdgeS005G011082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082F02LogValue.lo) - (1 : Rat))) = N3.frac (98397300413848649082810145223949) (103613265459656599943889551360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (150777145550319401 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (2590331636491414998597238784 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (170098166322500000 : Int) * (687886689437 : Int) * (2590331636491414998597238784 : Int) = (3656508265965272808919765625 : Int) * 150777145550319401 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G011082Y * q11EdgeS005G011082F02AtanValue.lo) = N3.frac (3656508265965272808919765625) (2590331636491414998597238784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (103613265459656599943889551360000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2590331636491414998597238784 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (103613265459656599943889551360000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((98397300413848649082810145223949 : Int) * 2590331636491414998597238784 + (3656508265965272808919765625 : Int) * 103613265459656599943889551360000) * (103613265459656599943889551360000 : Int) = (244657631052459561439600770223949 : Int) * 103613265459656599943889551360000 * 2590331636491414998597238784 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G011082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G011082Y * q11EdgeS005G011082F02AtanValue.lo)) = N3.frac (244657631052459561439600770223949) (103613265459656599943889551360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((2811513789971 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (612490534419 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082F02LogValue.hi) - (1 : Rat)) = N3.frac (612490534419) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (753885727751597005000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (1657812247354505599102232821760000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (2570418183070702642349 : Int) * (612490534419 : Int) * (1657812247354505599102232821760000 : Int) = (1574356806629289639874174431510231 : Int) * 753885727751597005000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G011082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082F02LogValue.hi) - (1 : Rat))) = N3.frac (1574356806629289639874174431510231) (1657812247354505599102232821760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (150777145550319401 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (1295165818245707499298619392 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (170098166322500000 : Int) * (343943344719 : Int) * (1295165818245707499298619392 : Int) = (1828254132985294188308671875 : Int) * 150777145550319401 * 274877906944 := by decide +kernel
  have hBridge72 : (q11EdgeS005G011082Y * q11EdgeS005G011082F02AtanValue.hi) = N3.frac (1828254132985294188308671875) (1295165818245707499298619392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1657812247354505599102232821760000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1295165818245707499298619392 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1657812247354505599102232821760000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((1574356806629289639874174431510231 : Int) * 1295165818245707499298619392 + (1828254132985294188308671875 : Int) * 1657812247354505599102232821760000) * (1657812247354505599102232821760000 : Int) = (3914522096850466200909274431510231 : Int) * 1657812247354505599102232821760000 * 1295165818245707499298619392 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G011082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G011082Y * q11EdgeS005G011082F02AtanValue.hi)) = N3.frac (3914522096850466200909274431510231) (1657812247354505599102232821760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (103613265459656599943889551360000 : Nat) := by decide +kernel
  have hInt79 : (2596230405179 : Int) * 103613265459656599943889551360000 ≤ (244657631052459561439600770223949 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (244657631052459561439600770223949 : Int) * 1099511627776 < ((2596230405179 : Int)+1) * 103613265459656599943889551360000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G011082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G011082Y * q11EdgeS005G011082F02AtanValue.lo))) = N3.frac (2596230405179) 1099511627776 := root129_rdn_cert (2596230405179 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1657812247354505599102232821760000 : Nat) := by decide +kernel
  have hInt83 : ((2596230405188 : Int)-1) * 1657812247354505599102232821760000 < (3914522096850466200909274431510231 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (3914522096850466200909274431510231 : Int) * 1099511627776 ≤ (2596230405188 : Int) * 1657812247354505599102232821760000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G011082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G011082Y * q11EdgeS005G011082F02AtanValue.hi))) = N3.frac (2596230405188) 1099511627776 := root129_rup_cert (2596230405188 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G011082F02.g.lo = N3.frac (2596230405179) (1099511627776) := by simp only [q11EdgeS005G011082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (2596230405179 : Int) * 1099511627776 = (2596230405179 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G011082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G011082Y * q11EdgeS005G011082F02AtanValue.lo))) = q11EdgeS005G011082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G011082F02.g.hi = N3.frac (649057601297) (274877906944) := by simp only [q11EdgeS005G011082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (2596230405188 : Int) * 274877906944 = (649057601297 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G011082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G011082Y * q11EdgeS005G011082F02AtanValue.hi))) = q11EdgeS005G011082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G011082F02.l.lo = N3.frac (175719611873) (137438953472) := by simp only [q11EdgeS005G011082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (175719611873 : Int) * 137438953472 = (175719611873 : Int) * 137438953472 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082F02LogValue.lo) = q11EdgeS005G011082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G011082F02.l.hi = N3.frac (2811513789971) (2199023255552) := by simp only [q11EdgeS005G011082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (2811513789971 : Int) * 2199023255552 = (2811513789971 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082F02LogValue.hi) = q11EdgeS005G011082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G011082F02.a.lo = N3.frac (687886689437) (549755813888) := by simp only [q11EdgeS005G011082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (687886689437 : Int) * 549755813888 = (687886689437 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G011082F02AtanValue.lo = q11EdgeS005G011082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G011082F02.a.hi = N3.frac (343943344719) (274877906944) := by simp only [q11EdgeS005G011082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (343943344719 : Int) * 274877906944 = (343943344719 : Int) * 274877906944 := by decide +kernel
  have hBridge115 : q11EdgeS005G011082F02AtanValue.hi = q11EdgeS005G011082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G011082F02_exact : edge (q11EdgeS005G011082X + frequencyEdge 2) q11EdgeS005G011082Y = q11EdgeS005G011082F02 := by
  rw [q11EdgeS005G011082F02U_exact]
  exact q11EdgeS005G011082F02AtU_exact

end Li2Lean.P0.Q11Data
end
