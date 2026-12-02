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

def q11EdgeS005G011082F00U : Rat := ((1062646727567508632349 : Rat) / 753885727751597005000)
def q11EdgeS005G011082F00LogArgument : Rat := ((1852552722266856740092044641236632449257801 : Rat) / 568343690507555038615793327924970025000000)
def q11EdgeS005G011082F00AtanArgument : Rat := ((1062646727567508632349 : Rat) / 850490831612500000000)
theorem q11EdgeS005G011082F00U_exact : q11EdgeS005G011082X + frequencyEdge 0 = q11EdgeS005G011082F00U := by
  have hBridge1 : q11EdgeS005G011082X = N3.frac (685703863691710129849) (753885727751597005000) := by simp only [q11EdgeS005G011082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (753885727751597005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (753885727751597005000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((685703863691710129849 : Int) * 2 + (1 : Int) * 753885727751597005000) * (753885727751597005000 : Int) = (1062646727567508632349 : Int) * 753885727751597005000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G011082X + frequencyEdge 0) = N3.frac (1062646727567508632349) (753885727751597005000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G011082F00U = N3.frac (1062646727567508632349) (753885727751597005000) := by simp only [q11EdgeS005G011082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (753885727751597005000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (753885727751597005000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1062646727567508632349 : Int) * 753885727751597005000 = (1062646727567508632349 : Int) * 753885727751597005000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G011082X + frequencyEdge 0) = q11EdgeS005G011082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G011082F00LogArgument_exact : q11EdgeS005G011082F00U ^ 2 + q11EdgeS005G011082Y ^ 2 = q11EdgeS005G011082F00LogArgument := by
  have hBridge1 : q11EdgeS005G011082F00U = N3.frac (1062646727567508632349) (753885727751597005000) := by simp only [q11EdgeS005G011082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (753885727751597005000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (753885727751597005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (568343690507555038615793327924970025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1062646727567508632349 : Int) * (1062646727567508632349 : Int) * (568343690507555038615793327924970025000000 : Int) = (1129218067609934910741888391236632449257801 : Int) * 753885727751597005000 * 753885727751597005000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G011082F00U * q11EdgeS005G011082F00U) = N3.frac (1129218067609934910741888391236632449257801) (568343690507555038615793327924970025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082F00U ^ 2) = (q11EdgeS005G011082F00U * q11EdgeS005G011082F00U) := pow_two q11EdgeS005G011082F00U
  have hBridge8 : (q11EdgeS005G011082F00U ^ 2) = N3.frac (1129218067609934910741888391236632449257801) (568343690507555038615793327924970025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1129218067609934910741888391236632449257801 : Int) * 22733747620302201544631733116998801 + (28933386186276873174006250000000000 : Int) * 568343690507555038615793327924970025000000) * (568343690507555038615793327924970025000000 : Int) = (1852552722266856740092044641236632449257801 : Int) * 568343690507555038615793327924970025000000 * 22733747620302201544631733116998801 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G011082F00U ^ 2) + (q11EdgeS005G011082Y ^ 2)) = N3.frac (1852552722266856740092044641236632449257801) (568343690507555038615793327924970025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G011082F00LogArgument = N3.frac (1852552722266856740092044641236632449257801) (568343690507555038615793327924970025000000) := by simp only [q11EdgeS005G011082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (568343690507555038615793327924970025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (568343690507555038615793327924970025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1852552722266856740092044641236632449257801 : Int) * 568343690507555038615793327924970025000000 = (1852552722266856740092044641236632449257801 : Int) * 568343690507555038615793327924970025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G011082F00U ^ 2) + (q11EdgeS005G011082Y ^ 2)) = q11EdgeS005G011082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G011082F00AtanArgument_exact : q11EdgeS005G011082F00U / q11EdgeS005G011082Y = q11EdgeS005G011082F00AtanArgument := by
  have hBridge1 : q11EdgeS005G011082F00U = N3.frac (1062646727567508632349) (753885727751597005000) := by simp only [q11EdgeS005G011082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G011082Y = N3.frac (170098166322500000) (150777145550319401) := by simp only [q11EdgeS005G011082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (753885727751597005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (150777145550319401 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (850490831612500000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (170098166322500000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1062646727567508632349 : Int) * 150777145550319401 * (850490831612500000000 : Int) = (1062646727567508632349 : Int) * 753885727751597005000 * (170098166322500000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G011082F00U / q11EdgeS005G011082Y) = N3.frac (1062646727567508632349) (850490831612500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G011082F00AtanArgument = N3.frac (1062646727567508632349) (850490831612500000000) := by simp only [q11EdgeS005G011082F00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (850490831612500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (850490831612500000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1062646727567508632349 : Int) * 850490831612500000000 = (1062646727567508632349 : Int) * 850490831612500000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G011082F00U / q11EdgeS005G011082Y) = q11EdgeS005G011082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G011082F00LogK : Int := 2
def q11EdgeS005G011082F00LogDown : Rat := ((55998885809 : Rat) / 68719476736)
def q11EdgeS005G011082F00LogUp : Rat := ((895982172945 : Rat) / 1099511627776)
def q11EdgeS005G011082F00LogY : Rat := ((-12720590927 : Rat) / 124718362545)
theorem q11EdgeS005G011082F00LogK_exact : logRed q11EdgeS005G011082F00LogArgument = q11EdgeS005G011082F00LogK := by
  have hBridge1 : q11EdgeS005G011082F00LogArgument = N3.frac (1852552722266856740092044641236632449257801) (568343690507555038615793327924970025000000) := by simp only [q11EdgeS005G011082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (568343690507555038615793327924970025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (224469150702474608104816341704893934582201 : Int) * 1852552722266856740092044641236632449257801 + (-731671597915400533529496411973755217921579 : Int) * 568343690507555038615793327924970025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G011082F00LogArgument.num = (1852552722266856740092044641236632449257801 : Int) ∧ q11EdgeS005G011082F00LogArgument.den = (568343690507555038615793327924970025000000 : Nat) := N3.canonical hInt2 (224469150702474608104816341704893934582201) (-731671597915400533529496411973755217921579) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 1852552722266856740092044641236632449257801 := by decide +kernel
  have hInt6 : (1852552722266856740092044641236632449257801 : Nat) < 2 ^ (140 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 1852552722266856740092044641236632449257801 = 140 := N3.log2 hInt5 hInt6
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
  have hInt21 : (1852552722266856740092044641236632449257801 : Int) * 1 * (2273374762030220154463173311699880100000000 : Int) = (1852552722266856740092044641236632449257801 : Int) * 568343690507555038615793327924970025000000 * (4 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G011082F00LogArgument / pow2z (2 : Int)) = N3.frac (1852552722266856740092044641236632449257801) (2273374762030220154463173311699880100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (1852552722266856740092044641236632449257801 : Int) * 3 ≤ (4 : Int) * 2273374762030220154463173311699880100000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G011082F00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (2273374762030220154463173311699880100000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 2273374762030220154463173311699880100000000 ≤ (1852552722266856740092044641236632449257801 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G011082F00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (140 : Int) - 138 = 2 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G011082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G011082F00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1852552722266856740092044641236632449257801 : Int) - (Nat.log2 568343690507555038615793327924970025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G011082F00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS005G011082F00LogDown_exact : rdn (q11EdgeS005G011082F00LogArgument / pow2z q11EdgeS005G011082F00LogK) = q11EdgeS005G011082F00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G011082F00LogK = pow2z (2 : Int) := by simp only [q11EdgeS005G011082F00LogK]
  have hBridge8 : pow2z q11EdgeS005G011082F00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082F00LogArgument = N3.frac (1852552722266856740092044641236632449257801) (568343690507555038615793327924970025000000) := by simp only [q11EdgeS005G011082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (568343690507555038615793327924970025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2273374762030220154463173311699880100000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1852552722266856740092044641236632449257801 : Int) * 1 * (2273374762030220154463173311699880100000000 : Int) = (1852552722266856740092044641236632449257801 : Int) * 568343690507555038615793327924970025000000 * (4 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G011082F00LogArgument / pow2z q11EdgeS005G011082F00LogK) = N3.frac (1852552722266856740092044641236632449257801) (2273374762030220154463173311699880100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2273374762030220154463173311699880100000000 : Nat) := by decide +kernel
  have hInt17 : (895982172944 : Int) * 2273374762030220154463173311699880100000000 ≤ (1852552722266856740092044641236632449257801 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (1852552722266856740092044641236632449257801 : Int) * 1099511627776 < ((895982172944 : Int)+1) * 2273374762030220154463173311699880100000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G011082F00LogArgument / pow2z q11EdgeS005G011082F00LogK)) = N3.frac (895982172944) 1099511627776 := root129_rdn_cert (895982172944 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G011082F00LogDown = N3.frac (55998885809) (68719476736) := by simp only [q11EdgeS005G011082F00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (895982172944 : Int) * 68719476736 = (55998885809 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G011082F00LogArgument / pow2z q11EdgeS005G011082F00LogK)) = q11EdgeS005G011082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G011082F00LogUp_exact : rup (q11EdgeS005G011082F00LogArgument / pow2z q11EdgeS005G011082F00LogK) = q11EdgeS005G011082F00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G011082F00LogK = pow2z (2 : Int) := by simp only [q11EdgeS005G011082F00LogK]
  have hBridge8 : pow2z q11EdgeS005G011082F00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082F00LogArgument = N3.frac (1852552722266856740092044641236632449257801) (568343690507555038615793327924970025000000) := by simp only [q11EdgeS005G011082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (568343690507555038615793327924970025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2273374762030220154463173311699880100000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1852552722266856740092044641236632449257801 : Int) * 1 * (2273374762030220154463173311699880100000000 : Int) = (1852552722266856740092044641236632449257801 : Int) * 568343690507555038615793327924970025000000 * (4 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G011082F00LogArgument / pow2z q11EdgeS005G011082F00LogK) = N3.frac (1852552722266856740092044641236632449257801) (2273374762030220154463173311699880100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2273374762030220154463173311699880100000000 : Nat) := by decide +kernel
  have hInt17 : ((895982172945 : Int)-1) * 2273374762030220154463173311699880100000000 < (1852552722266856740092044641236632449257801 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (1852552722266856740092044641236632449257801 : Int) * 1099511627776 ≤ (895982172945 : Int) * 2273374762030220154463173311699880100000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G011082F00LogArgument / pow2z q11EdgeS005G011082F00LogK)) = N3.frac (895982172945) 1099511627776 := root129_rup_cert (895982172945 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G011082F00LogUp = N3.frac (895982172945) (1099511627776) := by simp only [q11EdgeS005G011082F00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (895982172945 : Int) * 1099511627776 = (895982172945 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G011082F00LogArgument / pow2z q11EdgeS005G011082F00LogK)) = q11EdgeS005G011082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G011082F00LogY_exact : logCoordinate q11EdgeS005G011082F00LogDown = q11EdgeS005G011082F00LogY := by
  have hBridge1 : q11EdgeS005G011082F00LogDown = N3.frac (55998885809) (68719476736) := by simp only [q11EdgeS005G011082F00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((55998885809 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-12720590927 : Int) * 68719476736 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G011082F00LogDown - (1 : Rat)) = N3.frac (-12720590927) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((55998885809 : Int) * 1 + (1 : Int) * 68719476736) * (68719476736 : Int) = (124718362545 : Int) * 68719476736 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G011082F00LogDown + (1 : Rat)) = N3.frac (124718362545) (68719476736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (124718362545 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (124718362545 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-12720590927 : Int) * 68719476736 * (124718362545 : Int) = (-12720590927 : Int) * 68719476736 * (124718362545 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G011082F00LogDown - (1 : Rat)) / (q11EdgeS005G011082F00LogDown + (1 : Rat))) = N3.frac (-12720590927) (124718362545) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G011082F00LogDown = ((q11EdgeS005G011082F00LogDown - (1 : Rat)) / (q11EdgeS005G011082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G011082F00LogDown = N3.frac (-12720590927) (124718362545) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G011082F00LogY = N3.frac (-12720590927) (124718362545) := by simp only [q11EdgeS005G011082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (124718362545 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (124718362545 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-12720590927 : Int) * 124718362545 = (-12720590927 : Int) * 124718362545 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G011082F00LogDown = q11EdgeS005G011082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G011082F00LogH0 : Rat := ((11280589303287219078983494581940266868543164843605782345054226149715210580454466901602667726160838759636297164 : Rat) / 11241363304848319055124484053361043998665619385841784895503748557037756377474488001126977215011824430869140625)
def q11EdgeS005G011082F00LogH1 : Rat := ((242414968786411863475093199287829146325306021084507716067703683541501415386787437854491 : Rat) / 722700213936716094781276624914879271502958851233971033800049068712078989263731031640625)
def q11EdgeS005G011082F00LogH2 : Rat := ((9362000676370801257456514182874055777830981024334331946948100704 : Rat) / 46461944611194345166191610543212548919569765241220624488618140625)
def q11EdgeS005G011082F00LogH3 : Rat := ((430197620880059727998173949403579533249251 : Rat) / 2987009351076130809995858731560318568800625)
def q11EdgeS005G011082F00LogH4 : Rat := ((193667441545179932796 : Rat) / 1728296661767339875225)
def q11EdgeS005G011082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G011082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G011082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G011082F00LogP1 : Rat := ((161813433532074719329 : Rat) / 15554669955906058877025)
def q11EdgeS005G011082F00LogP2 : Rat := ((26183587271439163177377399863034126210241 : Rat) / 241947757437166595609664557256385804072850625)
def q11EdgeS005G011082F00LogP3 : Rat := ((4236856158578298692855994693952993632666061713015742520448289 : Rat) / 3763417513506741958461520454000216462485150984538870583578069390625)
def q11EdgeS005G011082F00LogP4 : Rat := ((685580242401070962203334468729999194528988728993056992214454489792191412933278081 : Rat) / 58538717328874003677283406618105220991739666949951653737803974565678398130362213562890625)
def q11EdgeS005G011082F00LogP5 : Rat := ((110936092984669370323792411695783474631396132768080935408060397137744759952878467802579948551982727649 : Rat) / 910550427692713843465083208322244563891915170253184576535803633120058266575433528091285154415957778900400390625)
def q11EdgeS005G011082F00LogP6 : Rat := ((17950950108482857720314972830739084958668627023383458054222192289401367377082001210883717753864993625468178797297523027521 : Rat) / 14163311380969268291348796638849668402662287810033239398347024856218493631480951730517067083646357654709767318415261189127558837890625)
theorem q11EdgeS005G011082F00LogH6_exact : hsum (q11EdgeS005G011082F00LogY ^ 2) 6 0 = q11EdgeS005G011082F00LogH6 := by
  have hBridge1 : q11EdgeS005G011082F00LogY = N3.frac (-12720590927) (124718362545) := by simp only [q11EdgeS005G011082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (124718362545 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (124718362545 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (15554669955906058877025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-12720590927 : Int) * (-12720590927 : Int) * (15554669955906058877025 : Int) = (161813433532074719329 : Int) * 124718362545 * 124718362545 := by decide +kernel
  have hBridge6 : (q11EdgeS005G011082F00LogY * q11EdgeS005G011082F00LogY) = N3.frac (161813433532074719329) (15554669955906058877025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082F00LogY ^ 2) = (q11EdgeS005G011082F00LogY * q11EdgeS005G011082F00LogY) := pow_two q11EdgeS005G011082F00LogY
  have hBridge8 : (q11EdgeS005G011082F00LogY ^ 2) = N3.frac (161813433532074719329) (15554669955906058877025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082F00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G011082F00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G011082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G011082F00LogH5_exact : hsum (q11EdgeS005G011082F00LogY ^ 2) 5 1 = q11EdgeS005G011082F00LogH5 := by
  have hBridge1 : q11EdgeS005G011082F00LogY = N3.frac (-12720590927) (124718362545) := by simp only [q11EdgeS005G011082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (124718362545 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (124718362545 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (15554669955906058877025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-12720590927 : Int) * (-12720590927 : Int) * (15554669955906058877025 : Int) = (161813433532074719329 : Int) * 124718362545 * 124718362545 := by decide +kernel
  have hBridge6 : (q11EdgeS005G011082F00LogY * q11EdgeS005G011082F00LogY) = N3.frac (161813433532074719329) (15554669955906058877025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082F00LogY ^ 2) = (q11EdgeS005G011082F00LogY * q11EdgeS005G011082F00LogY) := pow_two q11EdgeS005G011082F00LogY
  have hBridge8 : (q11EdgeS005G011082F00LogY ^ 2) = N3.frac (161813433532074719329) (15554669955906058877025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082F00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G011082F00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G011082F00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G011082F00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (15554669955906058877025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (161813433532074719329 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 15554669955906058877025 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G011082F00LogY ^ 2) * q11EdgeS005G011082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G011082F00LogY ^ 2) * q11EdgeS005G011082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G011082F00LogY ^ 2) * q11EdgeS005G011082F00LogH6)) = q11EdgeS005G011082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G011082F00LogY ^ 2) 5 0 q11EdgeS005G011082F00LogH6 q11EdgeS005G011082F00LogH5 q11EdgeS005G011082F00LogH6_exact hBridge32
theorem q11EdgeS005G011082F00LogH4_exact : hsum (q11EdgeS005G011082F00LogY ^ 2) 4 2 = q11EdgeS005G011082F00LogH4 := by
  have hBridge1 : q11EdgeS005G011082F00LogY = N3.frac (-12720590927) (124718362545) := by simp only [q11EdgeS005G011082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (124718362545 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (124718362545 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (15554669955906058877025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-12720590927 : Int) * (-12720590927 : Int) * (15554669955906058877025 : Int) = (161813433532074719329 : Int) * 124718362545 * 124718362545 := by decide +kernel
  have hBridge6 : (q11EdgeS005G011082F00LogY * q11EdgeS005G011082F00LogY) = N3.frac (161813433532074719329) (15554669955906058877025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082F00LogY ^ 2) = (q11EdgeS005G011082F00LogY * q11EdgeS005G011082F00LogY) := pow_two q11EdgeS005G011082F00LogY
  have hBridge8 : (q11EdgeS005G011082F00LogY ^ 2) = N3.frac (161813433532074719329) (15554669955906058877025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082F00LogH4 = N3.frac (193667441545179932796) (1728296661767339875225) := by simp only [q11EdgeS005G011082F00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G011082F00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G011082F00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (15554669955906058877025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (15554669955906058877025 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (161813433532074719329 : Int) * (1 : Int) * (15554669955906058877025 : Int) = (14710312139279519939 : Int) * 15554669955906058877025 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G011082F00LogY ^ 2) * q11EdgeS005G011082F00LogH5) = N3.frac (14710312139279519939) (15554669955906058877025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (15554669955906058877025 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1728296661767339875225 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 15554669955906058877025 + (14710312139279519939 : Int) * 9) * (1728296661767339875225 : Int) = (193667441545179932796 : Int) * 9 * 15554669955906058877025 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G011082F00LogY ^ 2) * q11EdgeS005G011082F00LogH5)) = N3.frac (193667441545179932796) (1728296661767339875225) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1728296661767339875225 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1728296661767339875225 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (193667441545179932796 : Int) * 1728296661767339875225 = (193667441545179932796 : Int) * 1728296661767339875225 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G011082F00LogY ^ 2) * q11EdgeS005G011082F00LogH5)) = q11EdgeS005G011082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G011082F00LogY ^ 2) 4 1 q11EdgeS005G011082F00LogH5 q11EdgeS005G011082F00LogH4 q11EdgeS005G011082F00LogH5_exact hBridge32
theorem q11EdgeS005G011082F00LogH3_exact : hsum (q11EdgeS005G011082F00LogY ^ 2) 3 3 = q11EdgeS005G011082F00LogH3 := by
  have hBridge1 : q11EdgeS005G011082F00LogY = N3.frac (-12720590927) (124718362545) := by simp only [q11EdgeS005G011082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (124718362545 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (124718362545 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (15554669955906058877025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-12720590927 : Int) * (-12720590927 : Int) * (15554669955906058877025 : Int) = (161813433532074719329 : Int) * 124718362545 * 124718362545 := by decide +kernel
  have hBridge6 : (q11EdgeS005G011082F00LogY * q11EdgeS005G011082F00LogY) = N3.frac (161813433532074719329) (15554669955906058877025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082F00LogY ^ 2) = (q11EdgeS005G011082F00LogY * q11EdgeS005G011082F00LogY) := pow_two q11EdgeS005G011082F00LogY
  have hBridge8 : (q11EdgeS005G011082F00LogY ^ 2) = N3.frac (161813433532074719329) (15554669955906058877025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082F00LogH3 = N3.frac (430197620880059727998173949403579533249251) (2987009351076130809995858731560318568800625) := by simp only [q11EdgeS005G011082F00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G011082F00LogH4 = N3.frac (193667441545179932796) (1728296661767339875225) := by simp only [q11EdgeS005G011082F00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (15554669955906058877025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1728296661767339875225 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2987009351076130809995858731560318568800625 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (161813433532074719329 : Int) * (193667441545179932796 : Int) * (2987009351076130809995858731560318568800625 : Int) = (3481999297755326570194130609248309134876 : Int) * 15554669955906058877025 * 1728296661767339875225 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G011082F00LogY ^ 2) * q11EdgeS005G011082F00LogH4) = N3.frac (3481999297755326570194130609248309134876) (2987009351076130809995858731560318568800625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2987009351076130809995858731560318568800625 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2987009351076130809995858731560318568800625 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2987009351076130809995858731560318568800625 + (3481999297755326570194130609248309134876 : Int) * 7) * (2987009351076130809995858731560318568800625 : Int) = (430197620880059727998173949403579533249251 : Int) * 7 * 2987009351076130809995858731560318568800625 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G011082F00LogY ^ 2) * q11EdgeS005G011082F00LogH4)) = N3.frac (430197620880059727998173949403579533249251) (2987009351076130809995858731560318568800625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2987009351076130809995858731560318568800625 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2987009351076130809995858731560318568800625 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (430197620880059727998173949403579533249251 : Int) * 2987009351076130809995858731560318568800625 = (430197620880059727998173949403579533249251 : Int) * 2987009351076130809995858731560318568800625 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G011082F00LogY ^ 2) * q11EdgeS005G011082F00LogH4)) = q11EdgeS005G011082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G011082F00LogY ^ 2) 3 2 q11EdgeS005G011082F00LogH4 q11EdgeS005G011082F00LogH3 q11EdgeS005G011082F00LogH4_exact hBridge32
theorem q11EdgeS005G011082F00LogH2_exact : hsum (q11EdgeS005G011082F00LogY ^ 2) 2 4 = q11EdgeS005G011082F00LogH2 := by
  have hBridge1 : q11EdgeS005G011082F00LogY = N3.frac (-12720590927) (124718362545) := by simp only [q11EdgeS005G011082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (124718362545 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (124718362545 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (15554669955906058877025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-12720590927 : Int) * (-12720590927 : Int) * (15554669955906058877025 : Int) = (161813433532074719329 : Int) * 124718362545 * 124718362545 := by decide +kernel
  have hBridge6 : (q11EdgeS005G011082F00LogY * q11EdgeS005G011082F00LogY) = N3.frac (161813433532074719329) (15554669955906058877025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082F00LogY ^ 2) = (q11EdgeS005G011082F00LogY * q11EdgeS005G011082F00LogY) := pow_two q11EdgeS005G011082F00LogY
  have hBridge8 : (q11EdgeS005G011082F00LogY ^ 2) = N3.frac (161813433532074719329) (15554669955906058877025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082F00LogH2 = N3.frac (9362000676370801257456514182874055777830981024334331946948100704) (46461944611194345166191610543212548919569765241220624488618140625) := by simp only [q11EdgeS005G011082F00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G011082F00LogH3 = N3.frac (430197620880059727998173949403579533249251) (2987009351076130809995858731560318568800625) := by simp only [q11EdgeS005G011082F00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (15554669955906058877025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2987009351076130809995858731560318568800625 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (46461944611194345166191610543212548919569765241220624488618140625 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (161813433532074719329 : Int) * (430197620880059727998173949403579533249251 : Int) * (46461944611194345166191610543212548919569765241220624488618140625 : Int) = (69611754131932224218192074231545993917027976090207049224472579 : Int) * 15554669955906058877025 * 2987009351076130809995858731560318568800625 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G011082F00LogY ^ 2) * q11EdgeS005G011082F00LogH3) = N3.frac (69611754131932224218192074231545993917027976090207049224472579) (46461944611194345166191610543212548919569765241220624488618140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (46461944611194345166191610543212548919569765241220624488618140625 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (46461944611194345166191610543212548919569765241220624488618140625 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 46461944611194345166191610543212548919569765241220624488618140625 + (69611754131932224218192074231545993917027976090207049224472579 : Int) * 5) * (46461944611194345166191610543212548919569765241220624488618140625 : Int) = (9362000676370801257456514182874055777830981024334331946948100704 : Int) * 5 * 46461944611194345166191610543212548919569765241220624488618140625 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G011082F00LogY ^ 2) * q11EdgeS005G011082F00LogH3)) = N3.frac (9362000676370801257456514182874055777830981024334331946948100704) (46461944611194345166191610543212548919569765241220624488618140625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (46461944611194345166191610543212548919569765241220624488618140625 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (46461944611194345166191610543212548919569765241220624488618140625 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (9362000676370801257456514182874055777830981024334331946948100704 : Int) * 46461944611194345166191610543212548919569765241220624488618140625 = (9362000676370801257456514182874055777830981024334331946948100704 : Int) * 46461944611194345166191610543212548919569765241220624488618140625 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G011082F00LogY ^ 2) * q11EdgeS005G011082F00LogH3)) = q11EdgeS005G011082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G011082F00LogY ^ 2) 2 3 q11EdgeS005G011082F00LogH3 q11EdgeS005G011082F00LogH2 q11EdgeS005G011082F00LogH3_exact hBridge32
theorem q11EdgeS005G011082F00LogH1_exact : hsum (q11EdgeS005G011082F00LogY ^ 2) 1 5 = q11EdgeS005G011082F00LogH1 := by
  have hBridge1 : q11EdgeS005G011082F00LogY = N3.frac (-12720590927) (124718362545) := by simp only [q11EdgeS005G011082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (124718362545 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (124718362545 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (15554669955906058877025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-12720590927 : Int) * (-12720590927 : Int) * (15554669955906058877025 : Int) = (161813433532074719329 : Int) * 124718362545 * 124718362545 := by decide +kernel
  have hBridge6 : (q11EdgeS005G011082F00LogY * q11EdgeS005G011082F00LogY) = N3.frac (161813433532074719329) (15554669955906058877025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082F00LogY ^ 2) = (q11EdgeS005G011082F00LogY * q11EdgeS005G011082F00LogY) := pow_two q11EdgeS005G011082F00LogY
  have hBridge8 : (q11EdgeS005G011082F00LogY ^ 2) = N3.frac (161813433532074719329) (15554669955906058877025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082F00LogH1 = N3.frac (242414968786411863475093199287829146325306021084507716067703683541501415386787437854491) (722700213936716094781276624914879271502958851233971033800049068712078989263731031640625) := by simp only [q11EdgeS005G011082F00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G011082F00LogH2 = N3.frac (9362000676370801257456514182874055777830981024334331946948100704) (46461944611194345166191610543212548919569765241220624488618140625) := by simp only [q11EdgeS005G011082F00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (15554669955906058877025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (46461944611194345166191610543212548919569765241220624488618140625 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (722700213936716094781276624914879271502958851233971033800049068712078989263731031640625 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (161813433532074719329 : Int) * (9362000676370801257456514182874055777830981024334331946948100704 : Int) * (722700213936716094781276624914879271502958851233971033800049068712078989263731031640625 : Int) = (1514897474173165214667657649536055824319737339850704801020660637475085632210427307616 : Int) * 15554669955906058877025 * 46461944611194345166191610543212548919569765241220624488618140625 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G011082F00LogY ^ 2) * q11EdgeS005G011082F00LogH2) = N3.frac (1514897474173165214667657649536055824319737339850704801020660637475085632210427307616) (722700213936716094781276624914879271502958851233971033800049068712078989263731031640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (722700213936716094781276624914879271502958851233971033800049068712078989263731031640625 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (722700213936716094781276624914879271502958851233971033800049068712078989263731031640625 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 722700213936716094781276624914879271502958851233971033800049068712078989263731031640625 + (1514897474173165214667657649536055824319737339850704801020660637475085632210427307616 : Int) * 3) * (722700213936716094781276624914879271502958851233971033800049068712078989263731031640625 : Int) = (242414968786411863475093199287829146325306021084507716067703683541501415386787437854491 : Int) * 3 * 722700213936716094781276624914879271502958851233971033800049068712078989263731031640625 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G011082F00LogY ^ 2) * q11EdgeS005G011082F00LogH2)) = N3.frac (242414968786411863475093199287829146325306021084507716067703683541501415386787437854491) (722700213936716094781276624914879271502958851233971033800049068712078989263731031640625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (722700213936716094781276624914879271502958851233971033800049068712078989263731031640625 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (722700213936716094781276624914879271502958851233971033800049068712078989263731031640625 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (242414968786411863475093199287829146325306021084507716067703683541501415386787437854491 : Int) * 722700213936716094781276624914879271502958851233971033800049068712078989263731031640625 = (242414968786411863475093199287829146325306021084507716067703683541501415386787437854491 : Int) * 722700213936716094781276624914879271502958851233971033800049068712078989263731031640625 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G011082F00LogY ^ 2) * q11EdgeS005G011082F00LogH2)) = q11EdgeS005G011082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G011082F00LogY ^ 2) 1 4 q11EdgeS005G011082F00LogH2 q11EdgeS005G011082F00LogH1 q11EdgeS005G011082F00LogH2_exact hBridge32
theorem q11EdgeS005G011082F00LogH0_exact : hsum (q11EdgeS005G011082F00LogY ^ 2) 0 6 = q11EdgeS005G011082F00LogH0 := by
  have hBridge1 : q11EdgeS005G011082F00LogY = N3.frac (-12720590927) (124718362545) := by simp only [q11EdgeS005G011082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (124718362545 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (124718362545 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (15554669955906058877025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-12720590927 : Int) * (-12720590927 : Int) * (15554669955906058877025 : Int) = (161813433532074719329 : Int) * 124718362545 * 124718362545 := by decide +kernel
  have hBridge6 : (q11EdgeS005G011082F00LogY * q11EdgeS005G011082F00LogY) = N3.frac (161813433532074719329) (15554669955906058877025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082F00LogY ^ 2) = (q11EdgeS005G011082F00LogY * q11EdgeS005G011082F00LogY) := pow_two q11EdgeS005G011082F00LogY
  have hBridge8 : (q11EdgeS005G011082F00LogY ^ 2) = N3.frac (161813433532074719329) (15554669955906058877025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082F00LogH0 = N3.frac (11280589303287219078983494581940266868543164843605782345054226149715210580454466901602667726160838759636297164) (11241363304848319055124484053361043998665619385841784895503748557037756377474488001126977215011824430869140625) := by simp only [q11EdgeS005G011082F00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G011082F00LogH1 = N3.frac (242414968786411863475093199287829146325306021084507716067703683541501415386787437854491) (722700213936716094781276624914879271502958851233971033800049068712078989263731031640625) := by simp only [q11EdgeS005G011082F00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (15554669955906058877025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (722700213936716094781276624914879271502958851233971033800049068712078989263731031640625 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (11241363304848319055124484053361043998665619385841784895503748557037756377474488001126977215011824430869140625 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (161813433532074719329 : Int) * (242414968786411863475093199287829146325306021084507716067703683541501415386787437854491 : Int) * (11241363304848319055124484053361043998665619385841784895503748557037756377474488001126977215011824430869140625 : Int) = (39225998438900023859010528579222869877545457763997449550477592677454202979978900475690511149014328767156539 : Int) * 15554669955906058877025 * 722700213936716094781276624914879271502958851233971033800049068712078989263731031640625 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G011082F00LogY ^ 2) * q11EdgeS005G011082F00LogH1) = N3.frac (39225998438900023859010528579222869877545457763997449550477592677454202979978900475690511149014328767156539) (11241363304848319055124484053361043998665619385841784895503748557037756377474488001126977215011824430869140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (11241363304848319055124484053361043998665619385841784895503748557037756377474488001126977215011824430869140625 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11241363304848319055124484053361043998665619385841784895503748557037756377474488001126977215011824430869140625 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 11241363304848319055124484053361043998665619385841784895503748557037756377474488001126977215011824430869140625 + (39225998438900023859010528579222869877545457763997449550477592677454202979978900475690511149014328767156539 : Int) * 1) * (11241363304848319055124484053361043998665619385841784895503748557037756377474488001126977215011824430869140625 : Int) = (11280589303287219078983494581940266868543164843605782345054226149715210580454466901602667726160838759636297164 : Int) * 1 * 11241363304848319055124484053361043998665619385841784895503748557037756377474488001126977215011824430869140625 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G011082F00LogY ^ 2) * q11EdgeS005G011082F00LogH1)) = N3.frac (11280589303287219078983494581940266868543164843605782345054226149715210580454466901602667726160838759636297164) (11241363304848319055124484053361043998665619385841784895503748557037756377474488001126977215011824430869140625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11241363304848319055124484053361043998665619385841784895503748557037756377474488001126977215011824430869140625 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11241363304848319055124484053361043998665619385841784895503748557037756377474488001126977215011824430869140625 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11280589303287219078983494581940266868543164843605782345054226149715210580454466901602667726160838759636297164 : Int) * 11241363304848319055124484053361043998665619385841784895503748557037756377474488001126977215011824430869140625 = (11280589303287219078983494581940266868543164843605782345054226149715210580454466901602667726160838759636297164 : Int) * 11241363304848319055124484053361043998665619385841784895503748557037756377474488001126977215011824430869140625 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G011082F00LogY ^ 2) * q11EdgeS005G011082F00LogH1)) = q11EdgeS005G011082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G011082F00LogY ^ 2) 0 5 q11EdgeS005G011082F00LogH1 q11EdgeS005G011082F00LogH0 q11EdgeS005G011082F00LogH1_exact hBridge32
theorem q11EdgeS005G011082F00LogP0_exact : (q11EdgeS005G011082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G011082F00LogP0 := by
  have hBridge1 : q11EdgeS005G011082F00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G011082F00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G011082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G011082F00LogP1_exact : (q11EdgeS005G011082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G011082F00LogP1 := by
  have hBridge1 : q11EdgeS005G011082F00LogP1 = N3.frac (161813433532074719329) (15554669955906058877025) := by simp only [q11EdgeS005G011082F00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G011082F00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G011082F00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G011082F00LogY = N3.frac (-12720590927) (124718362545) := by simp only [q11EdgeS005G011082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (124718362545 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (124718362545 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (15554669955906058877025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12720590927 : Int) * (-12720590927 : Int) * (15554669955906058877025 : Int) = (161813433532074719329 : Int) * 124718362545 * 124718362545 := by decide +kernel
  have hBridge8 : (q11EdgeS005G011082F00LogY * q11EdgeS005G011082F00LogY) = N3.frac (161813433532074719329) (15554669955906058877025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082F00LogY ^ 2) = (q11EdgeS005G011082F00LogY * q11EdgeS005G011082F00LogY) := pow_two q11EdgeS005G011082F00LogY
  have hBridge10 : (q11EdgeS005G011082F00LogY ^ 2) = N3.frac (161813433532074719329) (15554669955906058877025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (15554669955906058877025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (15554669955906058877025 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (161813433532074719329 : Int) * (15554669955906058877025 : Int) = (161813433532074719329 : Int) * 1 * 15554669955906058877025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G011082F00LogP0 * (q11EdgeS005G011082F00LogY ^ 2)) = N3.frac (161813433532074719329) (15554669955906058877025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15554669955906058877025 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (15554669955906058877025 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (161813433532074719329 : Int) * 15554669955906058877025 = (161813433532074719329 : Int) * 15554669955906058877025 := by decide +kernel
  have hBridge19 : (q11EdgeS005G011082F00LogP0 * (q11EdgeS005G011082F00LogY ^ 2)) = q11EdgeS005G011082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082F00LogY ^ 2) 0 q11EdgeS005G011082F00LogP0 q11EdgeS005G011082F00LogP1 q11EdgeS005G011082F00LogP0_exact hBridge19
theorem q11EdgeS005G011082F00LogP2_exact : (q11EdgeS005G011082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G011082F00LogP2 := by
  have hBridge1 : q11EdgeS005G011082F00LogP2 = N3.frac (26183587271439163177377399863034126210241) (241947757437166595609664557256385804072850625) := by simp only [q11EdgeS005G011082F00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G011082F00LogP1 = N3.frac (161813433532074719329) (15554669955906058877025) := by simp only [q11EdgeS005G011082F00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G011082F00LogY = N3.frac (-12720590927) (124718362545) := by simp only [q11EdgeS005G011082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (124718362545 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (124718362545 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (15554669955906058877025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12720590927 : Int) * (-12720590927 : Int) * (15554669955906058877025 : Int) = (161813433532074719329 : Int) * 124718362545 * 124718362545 := by decide +kernel
  have hBridge8 : (q11EdgeS005G011082F00LogY * q11EdgeS005G011082F00LogY) = N3.frac (161813433532074719329) (15554669955906058877025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082F00LogY ^ 2) = (q11EdgeS005G011082F00LogY * q11EdgeS005G011082F00LogY) := pow_two q11EdgeS005G011082F00LogY
  have hBridge10 : (q11EdgeS005G011082F00LogY ^ 2) = N3.frac (161813433532074719329) (15554669955906058877025) := hBridge9.trans hBridge8
  have hInt11 : (15554669955906058877025 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (15554669955906058877025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (241947757437166595609664557256385804072850625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (161813433532074719329 : Int) * (161813433532074719329 : Int) * (241947757437166595609664557256385804072850625 : Int) = (26183587271439163177377399863034126210241 : Int) * 15554669955906058877025 * 15554669955906058877025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G011082F00LogP1 * (q11EdgeS005G011082F00LogY ^ 2)) = N3.frac (26183587271439163177377399863034126210241) (241947757437166595609664557256385804072850625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (241947757437166595609664557256385804072850625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (241947757437166595609664557256385804072850625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (26183587271439163177377399863034126210241 : Int) * 241947757437166595609664557256385804072850625 = (26183587271439163177377399863034126210241 : Int) * 241947757437166595609664557256385804072850625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G011082F00LogP1 * (q11EdgeS005G011082F00LogY ^ 2)) = q11EdgeS005G011082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082F00LogY ^ 2) 1 q11EdgeS005G011082F00LogP1 q11EdgeS005G011082F00LogP2 q11EdgeS005G011082F00LogP1_exact hBridge19
theorem q11EdgeS005G011082F00LogP3_exact : (q11EdgeS005G011082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G011082F00LogP3 := by
  have hBridge1 : q11EdgeS005G011082F00LogP3 = N3.frac (4236856158578298692855994693952993632666061713015742520448289) (3763417513506741958461520454000216462485150984538870583578069390625) := by simp only [q11EdgeS005G011082F00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G011082F00LogP2 = N3.frac (26183587271439163177377399863034126210241) (241947757437166595609664557256385804072850625) := by simp only [q11EdgeS005G011082F00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G011082F00LogY = N3.frac (-12720590927) (124718362545) := by simp only [q11EdgeS005G011082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (124718362545 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (124718362545 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (15554669955906058877025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12720590927 : Int) * (-12720590927 : Int) * (15554669955906058877025 : Int) = (161813433532074719329 : Int) * 124718362545 * 124718362545 := by decide +kernel
  have hBridge8 : (q11EdgeS005G011082F00LogY * q11EdgeS005G011082F00LogY) = N3.frac (161813433532074719329) (15554669955906058877025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082F00LogY ^ 2) = (q11EdgeS005G011082F00LogY * q11EdgeS005G011082F00LogY) := pow_two q11EdgeS005G011082F00LogY
  have hBridge10 : (q11EdgeS005G011082F00LogY ^ 2) = N3.frac (161813433532074719329) (15554669955906058877025) := hBridge9.trans hBridge8
  have hInt11 : (241947757437166595609664557256385804072850625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (15554669955906058877025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3763417513506741958461520454000216462485150984538870583578069390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (26183587271439163177377399863034126210241 : Int) * (161813433532074719329 : Int) * (3763417513506741958461520454000216462485150984538870583578069390625 : Int) = (4236856158578298692855994693952993632666061713015742520448289 : Int) * 241947757437166595609664557256385804072850625 * 15554669955906058877025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G011082F00LogP2 * (q11EdgeS005G011082F00LogY ^ 2)) = N3.frac (4236856158578298692855994693952993632666061713015742520448289) (3763417513506741958461520454000216462485150984538870583578069390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3763417513506741958461520454000216462485150984538870583578069390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3763417513506741958461520454000216462485150984538870583578069390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4236856158578298692855994693952993632666061713015742520448289 : Int) * 3763417513506741958461520454000216462485150984538870583578069390625 = (4236856158578298692855994693952993632666061713015742520448289 : Int) * 3763417513506741958461520454000216462485150984538870583578069390625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G011082F00LogP2 * (q11EdgeS005G011082F00LogY ^ 2)) = q11EdgeS005G011082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082F00LogY ^ 2) 2 q11EdgeS005G011082F00LogP2 q11EdgeS005G011082F00LogP3 q11EdgeS005G011082F00LogP2_exact hBridge19
theorem q11EdgeS005G011082F00LogP4_exact : (q11EdgeS005G011082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G011082F00LogP4 := by
  have hBridge1 : q11EdgeS005G011082F00LogP4 = N3.frac (685580242401070962203334468729999194528988728993056992214454489792191412933278081) (58538717328874003677283406618105220991739666949951653737803974565678398130362213562890625) := by simp only [q11EdgeS005G011082F00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G011082F00LogP3 = N3.frac (4236856158578298692855994693952993632666061713015742520448289) (3763417513506741958461520454000216462485150984538870583578069390625) := by simp only [q11EdgeS005G011082F00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G011082F00LogY = N3.frac (-12720590927) (124718362545) := by simp only [q11EdgeS005G011082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (124718362545 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (124718362545 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (15554669955906058877025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12720590927 : Int) * (-12720590927 : Int) * (15554669955906058877025 : Int) = (161813433532074719329 : Int) * 124718362545 * 124718362545 := by decide +kernel
  have hBridge8 : (q11EdgeS005G011082F00LogY * q11EdgeS005G011082F00LogY) = N3.frac (161813433532074719329) (15554669955906058877025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082F00LogY ^ 2) = (q11EdgeS005G011082F00LogY * q11EdgeS005G011082F00LogY) := pow_two q11EdgeS005G011082F00LogY
  have hBridge10 : (q11EdgeS005G011082F00LogY ^ 2) = N3.frac (161813433532074719329) (15554669955906058877025) := hBridge9.trans hBridge8
  have hInt11 : (3763417513506741958461520454000216462485150984538870583578069390625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (15554669955906058877025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (58538717328874003677283406618105220991739666949951653737803974565678398130362213562890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4236856158578298692855994693952993632666061713015742520448289 : Int) * (161813433532074719329 : Int) * (58538717328874003677283406618105220991739666949951653737803974565678398130362213562890625 : Int) = (685580242401070962203334468729999194528988728993056992214454489792191412933278081 : Int) * 3763417513506741958461520454000216462485150984538870583578069390625 * 15554669955906058877025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G011082F00LogP3 * (q11EdgeS005G011082F00LogY ^ 2)) = N3.frac (685580242401070962203334468729999194528988728993056992214454489792191412933278081) (58538717328874003677283406618105220991739666949951653737803974565678398130362213562890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (58538717328874003677283406618105220991739666949951653737803974565678398130362213562890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (58538717328874003677283406618105220991739666949951653737803974565678398130362213562890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (685580242401070962203334468729999194528988728993056992214454489792191412933278081 : Int) * 58538717328874003677283406618105220991739666949951653737803974565678398130362213562890625 = (685580242401070962203334468729999194528988728993056992214454489792191412933278081 : Int) * 58538717328874003677283406618105220991739666949951653737803974565678398130362213562890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G011082F00LogP3 * (q11EdgeS005G011082F00LogY ^ 2)) = q11EdgeS005G011082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082F00LogY ^ 2) 3 q11EdgeS005G011082F00LogP3 q11EdgeS005G011082F00LogP4 q11EdgeS005G011082F00LogP3_exact hBridge19
theorem q11EdgeS005G011082F00LogP5_exact : (q11EdgeS005G011082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G011082F00LogP5 := by
  have hBridge1 : q11EdgeS005G011082F00LogP5 = N3.frac (110936092984669370323792411695783474631396132768080935408060397137744759952878467802579948551982727649) (910550427692713843465083208322244563891915170253184576535803633120058266575433528091285154415957778900400390625) := by simp only [q11EdgeS005G011082F00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G011082F00LogP4 = N3.frac (685580242401070962203334468729999194528988728993056992214454489792191412933278081) (58538717328874003677283406618105220991739666949951653737803974565678398130362213562890625) := by simp only [q11EdgeS005G011082F00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G011082F00LogY = N3.frac (-12720590927) (124718362545) := by simp only [q11EdgeS005G011082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (124718362545 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (124718362545 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (15554669955906058877025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12720590927 : Int) * (-12720590927 : Int) * (15554669955906058877025 : Int) = (161813433532074719329 : Int) * 124718362545 * 124718362545 := by decide +kernel
  have hBridge8 : (q11EdgeS005G011082F00LogY * q11EdgeS005G011082F00LogY) = N3.frac (161813433532074719329) (15554669955906058877025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082F00LogY ^ 2) = (q11EdgeS005G011082F00LogY * q11EdgeS005G011082F00LogY) := pow_two q11EdgeS005G011082F00LogY
  have hBridge10 : (q11EdgeS005G011082F00LogY ^ 2) = N3.frac (161813433532074719329) (15554669955906058877025) := hBridge9.trans hBridge8
  have hInt11 : (58538717328874003677283406618105220991739666949951653737803974565678398130362213562890625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (15554669955906058877025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (910550427692713843465083208322244563891915170253184576535803633120058266575433528091285154415957778900400390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (685580242401070962203334468729999194528988728993056992214454489792191412933278081 : Int) * (161813433532074719329 : Int) * (910550427692713843465083208322244563891915170253184576535803633120058266575433528091285154415957778900400390625 : Int) = (110936092984669370323792411695783474631396132768080935408060397137744759952878467802579948551982727649 : Int) * 58538717328874003677283406618105220991739666949951653737803974565678398130362213562890625 * 15554669955906058877025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G011082F00LogP4 * (q11EdgeS005G011082F00LogY ^ 2)) = N3.frac (110936092984669370323792411695783474631396132768080935408060397137744759952878467802579948551982727649) (910550427692713843465083208322244563891915170253184576535803633120058266575433528091285154415957778900400390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (910550427692713843465083208322244563891915170253184576535803633120058266575433528091285154415957778900400390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (910550427692713843465083208322244563891915170253184576535803633120058266575433528091285154415957778900400390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (110936092984669370323792411695783474631396132768080935408060397137744759952878467802579948551982727649 : Int) * 910550427692713843465083208322244563891915170253184576535803633120058266575433528091285154415957778900400390625 = (110936092984669370323792411695783474631396132768080935408060397137744759952878467802579948551982727649 : Int) * 910550427692713843465083208322244563891915170253184576535803633120058266575433528091285154415957778900400390625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G011082F00LogP4 * (q11EdgeS005G011082F00LogY ^ 2)) = q11EdgeS005G011082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082F00LogY ^ 2) 4 q11EdgeS005G011082F00LogP4 q11EdgeS005G011082F00LogP5 q11EdgeS005G011082F00LogP4_exact hBridge19
theorem q11EdgeS005G011082F00LogP6_exact : (q11EdgeS005G011082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G011082F00LogP6 := by
  have hBridge1 : q11EdgeS005G011082F00LogP6 = N3.frac (17950950108482857720314972830739084958668627023383458054222192289401367377082001210883717753864993625468178797297523027521) (14163311380969268291348796638849668402662287810033239398347024856218493631480951730517067083646357654709767318415261189127558837890625) := by simp only [q11EdgeS005G011082F00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G011082F00LogP5 = N3.frac (110936092984669370323792411695783474631396132768080935408060397137744759952878467802579948551982727649) (910550427692713843465083208322244563891915170253184576535803633120058266575433528091285154415957778900400390625) := by simp only [q11EdgeS005G011082F00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G011082F00LogY = N3.frac (-12720590927) (124718362545) := by simp only [q11EdgeS005G011082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (124718362545 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (124718362545 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (15554669955906058877025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12720590927 : Int) * (-12720590927 : Int) * (15554669955906058877025 : Int) = (161813433532074719329 : Int) * 124718362545 * 124718362545 := by decide +kernel
  have hBridge8 : (q11EdgeS005G011082F00LogY * q11EdgeS005G011082F00LogY) = N3.frac (161813433532074719329) (15554669955906058877025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082F00LogY ^ 2) = (q11EdgeS005G011082F00LogY * q11EdgeS005G011082F00LogY) := pow_two q11EdgeS005G011082F00LogY
  have hBridge10 : (q11EdgeS005G011082F00LogY ^ 2) = N3.frac (161813433532074719329) (15554669955906058877025) := hBridge9.trans hBridge8
  have hInt11 : (910550427692713843465083208322244563891915170253184576535803633120058266575433528091285154415957778900400390625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (15554669955906058877025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (14163311380969268291348796638849668402662287810033239398347024856218493631480951730517067083646357654709767318415261189127558837890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (110936092984669370323792411695783474631396132768080935408060397137744759952878467802579948551982727649 : Int) * (161813433532074719329 : Int) * (14163311380969268291348796638849668402662287810033239398347024856218493631480951730517067083646357654709767318415261189127558837890625 : Int) = (17950950108482857720314972830739084958668627023383458054222192289401367377082001210883717753864993625468178797297523027521 : Int) * 910550427692713843465083208322244563891915170253184576535803633120058266575433528091285154415957778900400390625 * 15554669955906058877025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G011082F00LogP5 * (q11EdgeS005G011082F00LogY ^ 2)) = N3.frac (17950950108482857720314972830739084958668627023383458054222192289401367377082001210883717753864993625468178797297523027521) (14163311380969268291348796638849668402662287810033239398347024856218493631480951730517067083646357654709767318415261189127558837890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14163311380969268291348796638849668402662287810033239398347024856218493631480951730517067083646357654709767318415261189127558837890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (14163311380969268291348796638849668402662287810033239398347024856218493631480951730517067083646357654709767318415261189127558837890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (17950950108482857720314972830739084958668627023383458054222192289401367377082001210883717753864993625468178797297523027521 : Int) * 14163311380969268291348796638849668402662287810033239398347024856218493631480951730517067083646357654709767318415261189127558837890625 = (17950950108482857720314972830739084958668627023383458054222192289401367377082001210883717753864993625468178797297523027521 : Int) * 14163311380969268291348796638849668402662287810033239398347024856218493631480951730517067083646357654709767318415261189127558837890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G011082F00LogP5 * (q11EdgeS005G011082F00LogY ^ 2)) = q11EdgeS005G011082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082F00LogY ^ 2) 5 q11EdgeS005G011082F00LogP5 q11EdgeS005G011082F00LogP6 q11EdgeS005G011082F00LogP5_exact hBridge19
def q11EdgeS005G011082F00LogPositive : QI := ⟨((1299175783953 : Rat) / 1099511627776), ((324793945989 : Rat) / 274877906944)⟩
theorem q11EdgeS005G011082F00LogPositive_exact : logPos q11EdgeS005G011082F00LogArgument q11EdgeS005G011082F00LogK = q11EdgeS005G011082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G011082F00LogArgument q11EdgeS005G011082F00LogK q11EdgeS005G011082F00LogDown q11EdgeS005G011082F00LogUp q11EdgeS005G011082F00LogY q11EdgeS005G011082F00LogH0 q11EdgeS005G011082F00LogP6 q11EdgeS005G011082F00LogPositive
    q11EdgeS005G011082F00LogDown_exact q11EdgeS005G011082F00LogUp_exact q11EdgeS005G011082F00LogY_exact q11EdgeS005G011082F00LogH0_exact q11EdgeS005G011082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G011082F00LogDown = N3.frac (55998885809) (68719476736) := by simp only [q11EdgeS005G011082F00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G011082F00LogUp = N3.frac (895982172945) (1099511627776) := by simp only [q11EdgeS005G011082F00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G011082F00LogY = N3.frac (-12720590927) (124718362545) := by simp only [q11EdgeS005G011082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G011082F00LogH0 = N3.frac (11280589303287219078983494581940266868543164843605782345054226149715210580454466901602667726160838759636297164) (11241363304848319055124484053361043998665619385841784895503748557037756377474488001126977215011824430869140625) := by simp only [q11EdgeS005G011082F00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G011082F00LogP6 = N3.frac (17950950108482857720314972830739084958668627023383458054222192289401367377082001210883717753864993625468178797297523027521) (14163311380969268291348796638849668402662287810033239398347024856218493631480951730517067083646357654709767318415261189127558837890625) := by simp only [q11EdgeS005G011082F00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (68719476736 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 68719476736 < (55998885809 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G011082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (124718362545 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-12720590927 : Int) * 1 < (0 : Int) * 124718362545 := by decide +kernel
  have hBridge16 : q11EdgeS005G011082F00LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G011082F00LogY) = N3.frac (12720590927) (124718362545) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-12720590927) (124718362545))
  have hInt18 : (124718362545 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (11241363304848319055124484053361043998665619385841784895503748557037756377474488001126977215011824430869140625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1402004424154132012150847242273153811205275214790395968607341452943155511139249066012806712881799135831025769921337890625 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-12720590927 : Int) * (11280589303287219078983494581940266868543164843605782345054226149715210580454466901602667726160838759636297164 : Int) * (1402004424154132012150847242273153811205275214790395968607341452943155511139249066012806712881799135831025769921337890625 : Int) = (-143495761942608650291178737561783016783948884417437088863233572483073451343623495205148696836397286068539415524254231028 : Int) * 124718362545 * 11241363304848319055124484053361043998665619385841784895503748557037756377474488001126977215011824430869140625 := by decide +kernel
  have hBridge22 : (q11EdgeS005G011082F00LogY * q11EdgeS005G011082F00LogH0) = N3.frac (-143495761942608650291178737561783016783948884417437088863233572483073451343623495205148696836397286068539415524254231028) (1402004424154132012150847242273153811205275214790395968607341452943155511139249066012806712881799135831025769921337890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1402004424154132012150847242273153811205275214790395968607341452943155511139249066012806712881799135831025769921337890625 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1402004424154132012150847242273153811205275214790395968607341452943155511139249066012806712881799135831025769921337890625 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-143495761942608650291178737561783016783948884417437088863233572483073451343623495205148696836397286068539415524254231028 : Int) * (1402004424154132012150847242273153811205275214790395968607341452943155511139249066012806712881799135831025769921337890625 : Int) = (-286991523885217300582357475123566033567897768834874177726467144966146902687246990410297393672794572137078831048508462056 : Int) * 1 * 1402004424154132012150847242273153811205275214790395968607341452943155511139249066012806712881799135831025769921337890625 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G011082F00LogY * q11EdgeS005G011082F00LogH0)) = N3.frac (-286991523885217300582357475123566033567897768834874177726467144966146902687246990410297393672794572137078831048508462056) (1402004424154132012150847242273153811205275214790395968607341452943155511139249066012806712881799135831025769921337890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (124718362545 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (14163311380969268291348796638849668402662287810033239398347024856218493631480951730517067083646357654709767318415261189127558837890625 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1766425003649449816263811906253530375596266254290859639783821919739984586464814963188272712848292274548828687170706999846478695394861851806640625 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (12720590927 : Int) * (17950950108482857720314972830739084958668627023383458054222192289401367377082001210883717753864993625468178797297523027521 : Int) * (1766425003649449816263811906253530375596266254290859639783821919739984586464814963188272712848292274548828687170706999846478695394861851806640625 : Int) = (228346693080996705652070546972951110829522306913198633366423893278608392118303092338170433711843857095043351336116643543457203901967 : Int) * 124718362545 * 14163311380969268291348796638849668402662287810033239398347024856218493631480951730517067083646357654709767318415261189127558837890625 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G011082F00LogY) * q11EdgeS005G011082F00LogP6) = N3.frac (228346693080996705652070546972951110829522306913198633366423893278608392118303092338170433711843857095043351336116643543457203901967) (1766425003649449816263811906253530375596266254290859639783821919739984586464814963188272712848292274548828687170706999846478695394861851806640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (124718362545 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (124718362545 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (15554669955906058877025 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-12720590927 : Int) * (-12720590927 : Int) * (15554669955906058877025 : Int) = (161813433532074719329 : Int) * 124718362545 * 124718362545 := by decide +kernel
  have hBridge37 : (q11EdgeS005G011082F00LogY * q11EdgeS005G011082F00LogY) = N3.frac (161813433532074719329) (15554669955906058877025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G011082F00LogY ^ 2) = (q11EdgeS005G011082F00LogY * q11EdgeS005G011082F00LogY) := pow_two q11EdgeS005G011082F00LogY
  have hBridge39 : (q11EdgeS005G011082F00LogY ^ 2) = N3.frac (161813433532074719329) (15554669955906058877025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (15554669955906058877025 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (15554669955906058877025 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 15554669955906058877025 - (161813433532074719329 : Int) * 1) * (15554669955906058877025 : Int) = (15392856522373984157696 : Int) * 1 * 15554669955906058877025 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G011082F00LogY ^ 2)) = N3.frac (15392856522373984157696) (15554669955906058877025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1766425003649449816263811906253530375596266254290859639783821919739984586464814963188272712848292274548828687170706999846478695394861851806640625 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (15554669955906058877025 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (1748049088523787130331218564710272573312679938601496714993717263540681982563608402066710813011365734481658369083631703619856883305676800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (15392856522373984157696 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (228346693080996705652070546972951110829522306913198633366423893278608392118303092338170433711843857095043351336116643543457203901967 : Int) * 15554669955906058877025 * (1748049088523787130331218564710272573312679938601496714993717263540681982563608402066710813011365734481658369083631703619856883305676800000000000 : Int) = (228346693080996705652070546972951110829522306913198633366423893278608392118303092338170433711843857095043351336116643543457203901967 : Int) * 1766425003649449816263811906253530375596266254290859639783821919739984586464814963188272712848292274548828687170706999846478695394861851806640625 * (15392856522373984157696 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G011082F00LogY) * q11EdgeS005G011082F00LogP6) / ((1 : Rat) - (q11EdgeS005G011082F00LogY ^ 2))) = N3.frac (228346693080996705652070546972951110829522306913198633366423893278608392118303092338170433711843857095043351336116643543457203901967) (1748049088523787130331218564710272573312679938601496714993717263540681982563608402066710813011365734481658369083631703619856883305676800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (1748049088523787130331218564710272573312679938601496714993717263540681982563608402066710813011365734481658369083631703619856883305676800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (874024544261893565165609282355136286656339969300748357496858631770340991281804201033355406505682867240829184541815851809928441652838400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (228346693080996705652070546972951110829522306913198633366423893278608392118303092338170433711843857095043351336116643543457203901967 : Int) * (874024544261893565165609282355136286656339969300748357496858631770340991281804201033355406505682867240829184541815851809928441652838400000000000 : Int) = (228346693080996705652070546972951110829522306913198633366423893278608392118303092338170433711843857095043351336116643543457203901967 : Int) * 1 * 1748049088523787130331218564710272573312679938601496714993717263540681982563608402066710813011365734481658369083631703619856883305676800000000000 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G011082F00LogY) * q11EdgeS005G011082F00LogP6) / ((1 : Rat) - (q11EdgeS005G011082F00LogY ^ 2)))) = N3.frac (228346693080996705652070546972951110829522306913198633366423893278608392118303092338170433711843857095043351336116643543457203901967) (874024544261893565165609282355136286656339969300748357496858631770340991281804201033355406505682867240829184541815851809928441652838400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS005G011082F00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS005G011082F00LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS005G011082F00LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G011082F00LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((895982172945 : Int) * 68719476736 - (55998885809 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := by decide +kernel
  have hBridge71 : (q11EdgeS005G011082F00LogUp - q11EdgeS005G011082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (895982172944 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (55998885809 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 68719476736 * (895982172944 : Int) = (1 : Int) * 1099511627776 * (55998885809 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G011082F00LogUp - q11EdgeS005G011082F00LogDown) / q11EdgeS005G011082F00LogDown) = N3.frac (1) (895982172944) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1402004424154132012150847242273153811205275214790395968607341452943155511139249066012806712881799135831025769921337890625 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (874024544261893565165609282355136286656339969300748357496858631770340991281804201033355406505682867240829184541815851809928441652838400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (174804908852378713033121856471027257331267993860149671499371726354068198256360840206671081301136573448165836908363170361985688330567680000000000 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-286991523885217300582357475123566033567897768834874177726467144966146902687246990410297393672794572137078831048508462056 : Int) * 874024544261893565165609282355136286656339969300748357496858631770340991281804201033355406505682867240829184541815851809928441652838400000000000 - (228346693080996705652070546972951110829522306913198633366423893278608392118303092338170433711843857095043351336116643543457203901967 : Int) * 1402004424154132012150847242273153811205275214790395968607341452943155511139249066012806712881799135831025769921337890625) * (174804908852378713033121856471027257331267993860149671499371726354068198256360840206671081301136573448165836908363170361985688330567680000000000 : Int) = (-35782716737496860461274288285877607598548862183291129075974658737605467420513041139448327616430860630364911010855803968332417986050937885482499 : Int) * 1402004424154132012150847242273153811205275214790395968607341452943155511139249066012806712881799135831025769921337890625 * 874024544261893565165609282355136286656339969300748357496858631770340991281804201033355406505682867240829184541815851809928441652838400000000000 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G011082F00LogY * q11EdgeS005G011082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G011082F00LogY) * q11EdgeS005G011082F00LogP6) / ((1 : Rat) - (q11EdgeS005G011082F00LogY ^ 2))))) = N3.frac (-35782716737496860461274288285877607598548862183291129075974658737605467420513041139448327616430860630364911010855803968332417986050937885482499) (174804908852378713033121856471027257331267993860149671499371726354068198256360840206671081301136573448165836908363170361985688330567680000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G011082F00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (174804908852378713033121856471027257331267993860149671499371726354068198256360840206671081301136573448165836908363170361985688330567680000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (8535395940057554347320403147999377799378320012702620678680260075882236242986369150716361391657059250398722505291170427831332438016000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-35782716737496860461274288285877607598548862183291129075974658737605467420513041139448327616430860630364911010855803968332417986050937885482499 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 174804908852378713033121856471027257331267993860149671499371726354068198256360840206671081301136573448165836908363170361985688330567680000000000) * (8535395940057554347320403147999377799378320012702620678680260075882236242986369150716361391657059250398722505291170427831332438016000000000000000000000 : Int) = (10085368295929306618677363096886148419351867771384007141669816265517375690747176118294744525502407149608149618471905676453703532911678358904941040708969 : Int) * 174804908852378713033121856471027257331267993860149671499371726354068198256360840206671081301136573448165836908363170361985688330567680000000000 * 500000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G011082F00LogY * q11EdgeS005G011082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G011082F00LogY) * q11EdgeS005G011082F00LogP6) / ((1 : Rat) - (q11EdgeS005G011082F00LogY ^ 2))))) + ((q11EdgeS005G011082F00LogK : Rat) * L2.lo)) = N3.frac (10085368295929306618677363096886148419351867771384007141669816265517375690747176118294744525502407149608149618471905676453703532911678358904941040708969) (8535395940057554347320403147999377799378320012702620678680260075882236242986369150716361391657059250398722505291170427831332438016000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1402004424154132012150847242273153811205275214790395968607341452943155511139249066012806712881799135831025769921337890625 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (874024544261893565165609282355136286656339969300748357496858631770340991281804201033355406505682867240829184541815851809928441652838400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (874024544261893565165609282355136286656339969300748357496858631770340991281804201033355406505682867240829184541815851809928441652838400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-286991523885217300582357475123566033567897768834874177726467144966146902687246990410297393672794572137078831048508462056 : Int) * 874024544261893565165609282355136286656339969300748357496858631770340991281804201033355406505682867240829184541815851809928441652838400000000000 + (228346693080996705652070546972951110829522306913198633366423893278608392118303092338170433711843857095043351336116643543457203901967 : Int) * 1402004424154132012150847242273153811205275214790395968607341452943155511139249066012806712881799135831025769921337890625) * (874024544261893565165609282355136286656339969300748357496858631770340991281804201033355406505682867240829184541815851809928441652838400000000000 : Int) = (-178913583687027608920209448018083896898798408694796600766046896421294489316007988913005031897477962284400867340088933138989856643167775019608561 : Int) * 1402004424154132012150847242273153811205275214790395968607341452943155511139249066012806712881799135831025769921337890625 * 874024544261893565165609282355136286656339969300748357496858631770340991281804201033355406505682867240829184541815851809928441652838400000000000 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G011082F00LogY * q11EdgeS005G011082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G011082F00LogY) * q11EdgeS005G011082F00LogP6) / ((1 : Rat) - (q11EdgeS005G011082F00LogY ^ 2))))) = N3.frac (-178913583687027608920209448018083896898798408694796600766046896421294489316007988913005031897477962284400867340088933138989856643167775019608561) (874024544261893565165609282355136286656339969300748357496858631770340991281804201033355406505682867240829184541815851809928441652838400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (874024544261893565165609282355136286656339969300748357496858631770340991281804201033355406505682867240829184541815851809928441652838400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (895982172944 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (874024544261893565165609282355136286656339969300748357496858631770340991281804201033355406505682867240829184541815851809928441652838400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-178913583687027608920209448018083896898798408694796600766046896421294489316007988913005031897477962284400867340088933138989856643167775019608561 : Int) * 895982172944 + (1 : Int) * 874024544261893565165609282355136286656339969300748357496858631770340991281804201033355406505682867240829184541815851809928441652838400000000000) * (874024544261893565165609282355136286656339969300748357496858631770340991281804201033355406505682867240829184541815851809928441652838400000000000 : Int) = (-178913583686052115689813979886300257607869101235296085472833827980124967894652840822488623270113147192663419889359211709830707232454175019608561 : Int) * 874024544261893565165609282355136286656339969300748357496858631770340991281804201033355406505682867240829184541815851809928441652838400000000000 * 895982172944 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G011082F00LogY * q11EdgeS005G011082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G011082F00LogY) * q11EdgeS005G011082F00LogP6) / ((1 : Rat) - (q11EdgeS005G011082F00LogY ^ 2))))) + ((q11EdgeS005G011082F00LogUp - q11EdgeS005G011082F00LogDown) / q11EdgeS005G011082F00LogDown)) = N3.frac (-178913583686052115689813979886300257607869101235296085472833827980124967894652840822488623270113147192663419889359211709830707232454175019608561) (874024544261893565165609282355136286656339969300748357496858631770340991281804201033355406505682867240829184541815851809928441652838400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G011082F00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (874024544261893565165609282355136286656339969300748357496858631770340991281804201033355406505682867240829184541815851809928441652838400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (8535395940057554347320403147999377799378320012702620678680260075882236242986369150716361391657059250398722505291170427831332438016000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-178913583686052115689813979886300257607869101235296085472833827980124967894652840822488623270113147192663419889359211709830707232454175019608561 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 874024544261893565165609282355136286656339969300748357496858631770340991281804201033355406505682867240829184541815851809928441652838400000000000) * (8535395940057554347320403147999377799378320012702620678680260075882236242986369150716361391657059250398722505291170427831332438016000000000000000000000 : Int) = (10085368295943292816121752849147980133367555547222579724485755187846515006400555826676518908262219301573265301850139796241916824580468848274313998553751 : Int) * 874024544261893565165609282355136286656339969300748357496858631770340991281804201033355406505682867240829184541815851809928441652838400000000000 * 250000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G011082F00LogY * q11EdgeS005G011082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G011082F00LogY) * q11EdgeS005G011082F00LogP6) / ((1 : Rat) - (q11EdgeS005G011082F00LogY ^ 2))))) + ((q11EdgeS005G011082F00LogUp - q11EdgeS005G011082F00LogDown) / q11EdgeS005G011082F00LogDown)) + ((q11EdgeS005G011082F00LogK : Rat) * L2.hi)) = N3.frac (10085368295943292816121752849147980133367555547222579724485755187846515006400555826676518908262219301573265301850139796241916824580468848274313998553751) (8535395940057554347320403147999377799378320012702620678680260075882236242986369150716361391657059250398722505291170427831332438016000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (8535395940057554347320403147999377799378320012702620678680260075882236242986369150716361391657059250398722505291170427831332438016000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (1299175783953 : Int) * 8535395940057554347320403147999377799378320012702620678680260075882236242986369150716361391657059250398722505291170427831332438016000000000000000000000 ≤ (10085368295929306618677363096886148419351867771384007141669816265517375690747176118294744525502407149608149618471905676453703532911678358904941040708969 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (10085368295929306618677363096886148419351867771384007141669816265517375690747176118294744525502407149608149618471905676453703532911678358904941040708969 : Int) * 1099511627776 < ((1299175783953 : Int)+1) * 8535395940057554347320403147999377799378320012702620678680260075882236242986369150716361391657059250398722505291170427831332438016000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G011082F00LogY * q11EdgeS005G011082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G011082F00LogY) * q11EdgeS005G011082F00LogP6) / ((1 : Rat) - (q11EdgeS005G011082F00LogY ^ 2))))) + ((q11EdgeS005G011082F00LogK : Rat) * L2.lo))) = N3.frac (1299175783953) 1099511627776 := root129_rdn_cert (1299175783953 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (8535395940057554347320403147999377799378320012702620678680260075882236242986369150716361391657059250398722505291170427831332438016000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((1299175783956 : Int)-1) * 8535395940057554347320403147999377799378320012702620678680260075882236242986369150716361391657059250398722505291170427831332438016000000000000000000000 < (10085368295943292816121752849147980133367555547222579724485755187846515006400555826676518908262219301573265301850139796241916824580468848274313998553751 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (10085368295943292816121752849147980133367555547222579724485755187846515006400555826676518908262219301573265301850139796241916824580468848274313998553751 : Int) * 1099511627776 ≤ (1299175783956 : Int) * 8535395940057554347320403147999377799378320012702620678680260075882236242986369150716361391657059250398722505291170427831332438016000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G011082F00LogY * q11EdgeS005G011082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G011082F00LogY) * q11EdgeS005G011082F00LogP6) / ((1 : Rat) - (q11EdgeS005G011082F00LogY ^ 2))))) + ((q11EdgeS005G011082F00LogUp - q11EdgeS005G011082F00LogDown) / q11EdgeS005G011082F00LogDown)) + ((q11EdgeS005G011082F00LogK : Rat) * L2.hi))) = N3.frac (1299175783956) 1099511627776 := root129_rup_cert (1299175783956 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G011082F00LogPositive.lo = N3.frac (1299175783953) (1099511627776) := by simp only [q11EdgeS005G011082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G011082F00LogPositive.hi = N3.frac (324793945989) (274877906944) := by simp only [q11EdgeS005G011082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (1299175783953 : Int) * 1099511627776 = (1299175783953 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G011082F00LogY * q11EdgeS005G011082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G011082F00LogY) * q11EdgeS005G011082F00LogP6) / ((1 : Rat) - (q11EdgeS005G011082F00LogY ^ 2))))) + ((q11EdgeS005G011082F00LogK : Rat) * L2.lo))) = q11EdgeS005G011082F00LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (1299175783956 : Int) * 274877906944 = (324793945989 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G011082F00LogY * q11EdgeS005G011082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G011082F00LogY) * q11EdgeS005G011082F00LogP6) / ((1 : Rat) - (q11EdgeS005G011082F00LogY ^ 2))))) + ((q11EdgeS005G011082F00LogUp - q11EdgeS005G011082F00LogDown) / q11EdgeS005G011082F00LogDown)) + ((q11EdgeS005G011082F00LogK : Rat) * L2.hi))) = q11EdgeS005G011082F00LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G011082F00LogValue : QI := ⟨((1299175783953 : Rat) / 1099511627776), ((324793945989 : Rat) / 274877906944)⟩
theorem q11EdgeS005G011082F00LogValue_exact : logI q11EdgeS005G011082F00LogArgument = q11EdgeS005G011082F00LogValue := by
  refine q11LogI082_exact q11EdgeS005G011082F00LogArgument q11EdgeS005G011082F00LogK q11EdgeS005G011082F00LogPositive q11EdgeS005G011082F00LogValue q11EdgeS005G011082F00LogK_exact q11EdgeS005G011082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G011082F00LogArgument = N3.frac (1852552722266856740092044641236632449257801) (568343690507555038615793327924970025000000) := by simp only [q11EdgeS005G011082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (568343690507555038615793327924970025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 568343690507555038615793327924970025000000 < (1852552722266856740092044641236632449257801 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G011082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G011082F00LogPositive.lo = N3.frac (1299175783953) (1099511627776) := by simp only [q11EdgeS005G011082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G011082F00LogPositive.hi = N3.frac (324793945989) (274877906944) := by simp only [q11EdgeS005G011082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G011082F00LogValue.lo = N3.frac (1299175783953) (1099511627776) := by simp only [q11EdgeS005G011082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G011082F00LogValue.hi = N3.frac (324793945989) (274877906944) := by simp only [q11EdgeS005G011082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1299175783953 : Int) * 1099511627776 = (1299175783953 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G011082F00LogPositive.lo = q11EdgeS005G011082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (324793945989 : Int) * 274877906944 = (324793945989 : Int) * 274877906944 := by decide +kernel
  have hBridge20 : q11EdgeS005G011082F00LogPositive.hi = q11EdgeS005G011082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G011082F00AtanMagnitude : Rat := ((1062646727567508632349 : Rat) / 850490831612500000000)
def q11EdgeS005G011082F00AtanReduced : Rat := ((850490831612500000000 : Rat) / 1062646727567508632349)
def q11EdgeS005G011082F00AtanRatio : Rat := ((214023143747474102953 : Rat) / 6802059405107534529396)
def q11EdgeS005G011082F00AtanDown : Rat := ((34595542489 : Rat) / 1099511627776)
def q11EdgeS005G011082F00AtanUp : Rat := ((17297771245 : Rat) / 549755813888)
def q11EdgeS005G011082F00AtanIndex : Nat := 3
theorem q11EdgeS005G011082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G011082F00AtanArgument = q11EdgeS005G011082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS005G011082F00AtanArgument = N3.frac (1062646727567508632349) (850490831612500000000) := by simp only [q11EdgeS005G011082F00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (850490831612500000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 850490831612500000000 ≤ (1062646727567508632349 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G011082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G011082F00AtanMagnitude = N3.frac (1062646727567508632349) (850490831612500000000) := by simp only [q11EdgeS005G011082F00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (850490831612500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (850490831612500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1062646727567508632349 : Int) * 850490831612500000000 = (1062646727567508632349 : Int) * 850490831612500000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G011082F00AtanArgument = q11EdgeS005G011082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G011082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS005G011082F00AtanMagnitude = q11EdgeS005G011082F00AtanReduced := by
  have hBridge1 : q11EdgeS005G011082F00AtanMagnitude = N3.frac (1062646727567508632349) (850490831612500000000) := by simp only [q11EdgeS005G011082F00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (850490831612500000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 850490831612500000000 < (1062646727567508632349 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G011082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (850490831612500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1062646727567508632349 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1062646727567508632349 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 850490831612500000000 * (1062646727567508632349 : Int) = (850490831612500000000 : Int) * 1 * (1062646727567508632349 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G011082F00AtanMagnitude) = N3.frac (850490831612500000000) (1062646727567508632349) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G011082F00AtanReduced = N3.frac (850490831612500000000) (1062646727567508632349) := by simp only [q11EdgeS005G011082F00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (1062646727567508632349 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1062646727567508632349 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (850490831612500000000 : Int) * 1062646727567508632349 = (850490831612500000000 : Int) * 1062646727567508632349 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G011082F00AtanMagnitude) = q11EdgeS005G011082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G011082F00AtanIndex_exact : atIdx q11EdgeS005G011082F00AtanReduced = q11EdgeS005G011082F00AtanIndex := by
  have hBridge1 : q11EdgeS005G011082F00AtanReduced = N3.frac (850490831612500000000) (1062646727567508632349) := by simp only [q11EdgeS005G011082F00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (1062646727567508632349 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 1062646727567508632349 ≤ (850490831612500000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G011082F00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (1062646727567508632349 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 1062646727567508632349 ≤ (850490831612500000000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G011082F00AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (1062646727567508632349 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 1062646727567508632349 ≤ (850490831612500000000 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G011082F00AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G011082F00AtanIndex]
theorem q11EdgeS005G011082F00AtanRatio_exact : (q11EdgeS005G011082F00AtanReduced - (q11EdgeS005G011082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS005G011082F00AtanReduced * ((q11EdgeS005G011082F00AtanIndex : Rat) / 4)) = q11EdgeS005G011082F00AtanRatio := by
  have hBridge1 : q11EdgeS005G011082F00AtanReduced = N3.frac (850490831612500000000) (1062646727567508632349) := by simp only [q11EdgeS005G011082F00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G011082F00AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G011082F00AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G011082F00AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G011082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1062646727567508632349 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4250586910270034529396 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((850490831612500000000 : Int) * 4 - (3 : Int) * 1062646727567508632349) * (4250586910270034529396 : Int) = (214023143747474102953 : Int) * 1062646727567508632349 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G011082F00AtanReduced - ((q11EdgeS005G011082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (214023143747474102953) (4250586910270034529396) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1062646727567508632349 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (354215575855836210783 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (850490831612500000000 : Int) * (3 : Int) * (354215575855836210783 : Int) = (212622707903125000000 : Int) * 1062646727567508632349 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G011082F00AtanReduced * ((q11EdgeS005G011082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (212622707903125000000) (354215575855836210783) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (354215575855836210783 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (354215575855836210783 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 354215575855836210783 + (212622707903125000000 : Int) * 1) * (354215575855836210783 : Int) = (566838283758961210783 : Int) * 1 * 354215575855836210783 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G011082F00AtanReduced * ((q11EdgeS005G011082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (566838283758961210783) (354215575855836210783) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (4250586910270034529396 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (354215575855836210783 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (6802059405107534529396 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (566838283758961210783 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (214023143747474102953 : Int) * 354215575855836210783 * (6802059405107534529396 : Int) = (214023143747474102953 : Int) * 4250586910270034529396 * (566838283758961210783 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G011082F00AtanReduced - ((q11EdgeS005G011082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G011082F00AtanReduced * ((q11EdgeS005G011082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (214023143747474102953) (6802059405107534529396) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G011082F00AtanRatio = N3.frac (214023143747474102953) (6802059405107534529396) := by simp only [q11EdgeS005G011082F00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (6802059405107534529396 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (6802059405107534529396 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (214023143747474102953 : Int) * 6802059405107534529396 = (214023143747474102953 : Int) * 6802059405107534529396 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G011082F00AtanReduced - ((q11EdgeS005G011082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G011082F00AtanReduced * ((q11EdgeS005G011082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G011082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G011082F00AtanDown_exact : rdn q11EdgeS005G011082F00AtanRatio = q11EdgeS005G011082F00AtanDown := by
  have hBridge1 : q11EdgeS005G011082F00AtanRatio = N3.frac (214023143747474102953) (6802059405107534529396) := by simp only [q11EdgeS005G011082F00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (6802059405107534529396 : Nat) := by decide +kernel
  have hInt3 : (34595542489 : Int) * 6802059405107534529396 ≤ (214023143747474102953 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (214023143747474102953 : Int) * 1099511627776 < ((34595542489 : Int)+1) * 6802059405107534529396 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G011082F00AtanRatio) = N3.frac (34595542489) 1099511627776 := root129_rdn_cert (34595542489 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G011082F00AtanDown = N3.frac (34595542489) (1099511627776) := by simp only [q11EdgeS005G011082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (34595542489 : Int) * 1099511627776 = (34595542489 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G011082F00AtanRatio) = q11EdgeS005G011082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G011082F00AtanUp_exact : rup q11EdgeS005G011082F00AtanRatio = q11EdgeS005G011082F00AtanUp := by
  have hBridge1 : q11EdgeS005G011082F00AtanRatio = N3.frac (214023143747474102953) (6802059405107534529396) := by simp only [q11EdgeS005G011082F00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (6802059405107534529396 : Nat) := by decide +kernel
  have hInt3 : ((34595542490 : Int)-1) * 6802059405107534529396 < (214023143747474102953 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (214023143747474102953 : Int) * 1099511627776 ≤ (34595542490 : Int) * 6802059405107534529396 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G011082F00AtanRatio) = N3.frac (34595542490) 1099511627776 := root129_rup_cert (34595542490 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G011082F00AtanUp = N3.frac (17297771245) (549755813888) := by simp only [q11EdgeS005G011082F00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (34595542490 : Int) * 549755813888 = (17297771245 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G011082F00AtanRatio) = q11EdgeS005G011082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G011082F00AtanH0 : Rat := ((8944544869638046759798402756537592890148892175130682364046092403255436102826383213251823213724857298320920327202696103589173 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G011082F00AtanH1 : Rat := ((2465600606999847779214018859065654451928207421672719054833283870532637761632834432218872731732962427 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G011082F00AtanH2 : Rat := ((1223559827812708452377476747934127873167485357228736326787638611797165524693 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G011082F00AtanH3 : Rat := ((144577340674338689603246790215839078689883839845215 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G011082F00AtanH4 : Rat := ((13287412351719947082931847 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G011082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G011082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G011082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G011082F00AtanP1 : Rat := ((1196851560108204315121 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G011082F00AtanP2 : Rat := ((1432453656933442606714309051330804669244641 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G011082F00AtanP3 : Rat := ((1714434394083493266907542312747676411450713555335405311804516561 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G011082F00AtanP4 : Rat := ((2051923479261992886179479396215009869000179095601477632967340528285438331117507218881 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G011082F00AtanP5 : Rat := ((2455847817377370809287055742122417331480035733385437951387968011160482284705697241244837395551792044999601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G011082F00AtanP6 : Rat := ((2939285291616434692914396243588736267019824434651843193217471947632097002809854354108213281848176113716053686340957838923266721 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G011082F00AtanH6_exact : hsum (-q11EdgeS005G011082F00AtanDown ^ 2) 6 0 = q11EdgeS005G011082F00AtanH6 := by
  have hBridge1 : q11EdgeS005G011082F00AtanDown = N3.frac (34595542489) (1099511627776) := by simp only [q11EdgeS005G011082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34595542489 : Int) * (34595542489 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1196851560108204315121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G011082F00AtanDown * q11EdgeS005G011082F00AtanDown) = N3.frac (1196851560108204315121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082F00AtanDown ^ 2) = (q11EdgeS005G011082F00AtanDown * q11EdgeS005G011082F00AtanDown) := pow_two q11EdgeS005G011082F00AtanDown
  have hBridge8 : (q11EdgeS005G011082F00AtanDown ^ 2) = N3.frac (1196851560108204315121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G011082F00AtanDown ^ 2)) = N3.frac (-1196851560108204315121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1196851560108204315121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G011082F00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G011082F00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G011082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G011082F00AtanH5_exact : hsum (-q11EdgeS005G011082F00AtanDown ^ 2) 5 1 = q11EdgeS005G011082F00AtanH5 := by
  have hBridge1 : q11EdgeS005G011082F00AtanDown = N3.frac (34595542489) (1099511627776) := by simp only [q11EdgeS005G011082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34595542489 : Int) * (34595542489 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1196851560108204315121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G011082F00AtanDown * q11EdgeS005G011082F00AtanDown) = N3.frac (1196851560108204315121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082F00AtanDown ^ 2) = (q11EdgeS005G011082F00AtanDown * q11EdgeS005G011082F00AtanDown) := pow_two q11EdgeS005G011082F00AtanDown
  have hBridge8 : (q11EdgeS005G011082F00AtanDown ^ 2) = N3.frac (1196851560108204315121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G011082F00AtanDown ^ 2)) = N3.frac (-1196851560108204315121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1196851560108204315121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G011082F00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G011082F00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G011082F00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G011082F00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-1196851560108204315121 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G011082F00AtanDown ^ 2)) * q11EdgeS005G011082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G011082F00AtanDown ^ 2)) * q11EdgeS005G011082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G011082F00AtanDown ^ 2)) * q11EdgeS005G011082F00AtanH6)) = q11EdgeS005G011082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G011082F00AtanDown ^ 2) 5 0 q11EdgeS005G011082F00AtanH6 q11EdgeS005G011082F00AtanH5 q11EdgeS005G011082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_9b671b6eae260549 : q11EdgeS005G011082F00AtanH4 = N3.frac (13287412351719947082931847) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G011082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082F00AtanH4_exact : hsum (-q11EdgeS005G011082F00AtanDown ^ 2) 4 2 = q11EdgeS005G011082F00AtanH4 := by
  have hBridge1 : q11EdgeS005G011082F00AtanDown = N3.frac (34595542489) (1099511627776) := by simp only [q11EdgeS005G011082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34595542489 : Int) * (34595542489 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1196851560108204315121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G011082F00AtanDown * q11EdgeS005G011082F00AtanDown) = N3.frac (1196851560108204315121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082F00AtanDown ^ 2) = (q11EdgeS005G011082F00AtanDown * q11EdgeS005G011082F00AtanDown) := pow_two q11EdgeS005G011082F00AtanDown
  have hBridge8 : (q11EdgeS005G011082F00AtanDown ^ 2) = N3.frac (1196851560108204315121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G011082F00AtanDown ^ 2)) = N3.frac (-1196851560108204315121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1196851560108204315121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G011082F00AtanH4 = N3.frac (13287412351719947082931847) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9b671b6eae260549
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G011082F00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G011082F00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1196851560108204315121 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1196851560108204315121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G011082F00AtanDown ^ 2)) * q11EdgeS005G011082F00AtanH5) = N3.frac (-1196851560108204315121) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1196851560108204315121 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13287412351719947082931847 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G011082F00AtanDown ^ 2)) * q11EdgeS005G011082F00AtanH5)) = N3.frac (13287412351719947082931847) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13287412351719947082931847 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13287412351719947082931847 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G011082F00AtanDown ^ 2)) * q11EdgeS005G011082F00AtanH5)) = q11EdgeS005G011082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G011082F00AtanDown ^ 2) 4 1 q11EdgeS005G011082F00AtanH5 q11EdgeS005G011082F00AtanH4 q11EdgeS005G011082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_c28a236fd76660d5 : q11EdgeS005G011082F00AtanH3 = N3.frac (144577340674338689603246790215839078689883839845215) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G011082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082F00AtanH3_exact : hsum (-q11EdgeS005G011082F00AtanDown ^ 2) 3 3 = q11EdgeS005G011082F00AtanH3 := by
  have hBridge1 : q11EdgeS005G011082F00AtanDown = N3.frac (34595542489) (1099511627776) := by simp only [q11EdgeS005G011082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34595542489 : Int) * (34595542489 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1196851560108204315121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G011082F00AtanDown * q11EdgeS005G011082F00AtanDown) = N3.frac (1196851560108204315121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082F00AtanDown ^ 2) = (q11EdgeS005G011082F00AtanDown * q11EdgeS005G011082F00AtanDown) := pow_two q11EdgeS005G011082F00AtanDown
  have hBridge8 : (q11EdgeS005G011082F00AtanDown ^ 2) = N3.frac (1196851560108204315121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G011082F00AtanDown ^ 2)) = N3.frac (-1196851560108204315121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1196851560108204315121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G011082F00AtanH3 = N3.frac (144577340674338689603246790215839078689883839845215) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c28a236fd76660d5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G011082F00AtanH4 = N3.frac (13287412351719947082931847) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9b671b6eae260549
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1196851560108204315121 : Int) * (13287412351719947082931847 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-15903060202957042702572603296134322293354558487 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G011082F00AtanDown ^ 2)) * q11EdgeS005G011082F00AtanH4) = N3.frac (-15903060202957042702572603296134322293354558487) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-15903060202957042702572603296134322293354558487 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144577340674338689603246790215839078689883839845215 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G011082F00AtanDown ^ 2)) * q11EdgeS005G011082F00AtanH4)) = N3.frac (144577340674338689603246790215839078689883839845215) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144577340674338689603246790215839078689883839845215 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144577340674338689603246790215839078689883839845215 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G011082F00AtanDown ^ 2)) * q11EdgeS005G011082F00AtanH4)) = q11EdgeS005G011082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G011082F00AtanDown ^ 2) 3 2 q11EdgeS005G011082F00AtanH4 q11EdgeS005G011082F00AtanH3 q11EdgeS005G011082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e21bc0cb625949e9 : q11EdgeS005G011082F00AtanH2 = N3.frac (1223559827812708452377476747934127873167485357228736326787638611797165524693) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G011082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082F00AtanH2_exact : hsum (-q11EdgeS005G011082F00AtanDown ^ 2) 2 4 = q11EdgeS005G011082F00AtanH2 := by
  have hBridge1 : q11EdgeS005G011082F00AtanDown = N3.frac (34595542489) (1099511627776) := by simp only [q11EdgeS005G011082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34595542489 : Int) * (34595542489 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1196851560108204315121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G011082F00AtanDown * q11EdgeS005G011082F00AtanDown) = N3.frac (1196851560108204315121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082F00AtanDown ^ 2) = (q11EdgeS005G011082F00AtanDown * q11EdgeS005G011082F00AtanDown) := pow_two q11EdgeS005G011082F00AtanDown
  have hBridge8 : (q11EdgeS005G011082F00AtanDown ^ 2) = N3.frac (1196851560108204315121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G011082F00AtanDown ^ 2)) = N3.frac (-1196851560108204315121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1196851560108204315121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G011082F00AtanH2 = N3.frac (1223559827812708452377476747934127873167485357228736326787638611797165524693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e21bc0cb625949e9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G011082F00AtanH3 = N3.frac (144577340674338689603246790215839078689883839845215) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c28a236fd76660d5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1196851560108204315121 : Int) * (144577340674338689603246790215839078689883839845215 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-173037615742377604749684016142931660192196661213522238126897139723996015 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G011082F00AtanDown ^ 2)) * q11EdgeS005G011082F00AtanH3) = N3.frac (-173037615742377604749684016142931660192196661213522238126897139723996015) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-173037615742377604749684016142931660192196661213522238126897139723996015 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223559827812708452377476747934127873167485357228736326787638611797165524693 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G011082F00AtanDown ^ 2)) * q11EdgeS005G011082F00AtanH3)) = N3.frac (1223559827812708452377476747934127873167485357228736326787638611797165524693) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223559827812708452377476747934127873167485357228736326787638611797165524693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223559827812708452377476747934127873167485357228736326787638611797165524693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G011082F00AtanDown ^ 2)) * q11EdgeS005G011082F00AtanH3)) = q11EdgeS005G011082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G011082F00AtanDown ^ 2) 2 3 q11EdgeS005G011082F00AtanH3 q11EdgeS005G011082F00AtanH2 q11EdgeS005G011082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c10cc7a22d01f1f9 : q11EdgeS005G011082F00AtanH1 = N3.frac (2465600606999847779214018859065654451928207421672719054833283870532637761632834432218872731732962427) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G011082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082F00AtanH1_exact : hsum (-q11EdgeS005G011082F00AtanDown ^ 2) 1 5 = q11EdgeS005G011082F00AtanH1 := by
  have hBridge1 : q11EdgeS005G011082F00AtanDown = N3.frac (34595542489) (1099511627776) := by simp only [q11EdgeS005G011082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34595542489 : Int) * (34595542489 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1196851560108204315121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G011082F00AtanDown * q11EdgeS005G011082F00AtanDown) = N3.frac (1196851560108204315121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082F00AtanDown ^ 2) = (q11EdgeS005G011082F00AtanDown * q11EdgeS005G011082F00AtanDown) := pow_two q11EdgeS005G011082F00AtanDown
  have hBridge8 : (q11EdgeS005G011082F00AtanDown ^ 2) = N3.frac (1196851560108204315121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G011082F00AtanDown ^ 2)) = N3.frac (-1196851560108204315121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1196851560108204315121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G011082F00AtanH1 = N3.frac (2465600606999847779214018859065654451928207421672719054833283870532637761632834432218872731732962427) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c10cc7a22d01f1f9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G011082F00AtanH2 = N3.frac (1223559827812708452377476747934127873167485357228736326787638611797165524693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e21bc0cb625949e9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1196851560108204315121 : Int) * (1223559827812708452377476747934127873167485357228736326787638611797165524693 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-1464419488803365952231211560178240437916301649214894455549186502026021643805403057648478678782853 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G011082F00AtanDown ^ 2)) * q11EdgeS005G011082F00AtanH2) = N3.frac (-1464419488803365952231211560178240437916301649214894455549186502026021643805403057648478678782853) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-1464419488803365952231211560178240437916301649214894455549186502026021643805403057648478678782853 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2465600606999847779214018859065654451928207421672719054833283870532637761632834432218872731732962427 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G011082F00AtanDown ^ 2)) * q11EdgeS005G011082F00AtanH2)) = N3.frac (2465600606999847779214018859065654451928207421672719054833283870532637761632834432218872731732962427) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2465600606999847779214018859065654451928207421672719054833283870532637761632834432218872731732962427 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2465600606999847779214018859065654451928207421672719054833283870532637761632834432218872731732962427 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G011082F00AtanDown ^ 2)) * q11EdgeS005G011082F00AtanH2)) = q11EdgeS005G011082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G011082F00AtanDown ^ 2) 1 4 q11EdgeS005G011082F00AtanH2 q11EdgeS005G011082F00AtanH1 q11EdgeS005G011082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_5b3be700a80134f1 : q11EdgeS005G011082F00AtanH0 = N3.frac (8944544869638046759798402756537592890148892175130682364046092403255436102826383213251823213724857298320920327202696103589173) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G011082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082F00AtanH0_exact : hsum (-q11EdgeS005G011082F00AtanDown ^ 2) 0 6 = q11EdgeS005G011082F00AtanH0 := by
  have hBridge1 : q11EdgeS005G011082F00AtanDown = N3.frac (34595542489) (1099511627776) := by simp only [q11EdgeS005G011082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34595542489 : Int) * (34595542489 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1196851560108204315121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G011082F00AtanDown * q11EdgeS005G011082F00AtanDown) = N3.frac (1196851560108204315121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082F00AtanDown ^ 2) = (q11EdgeS005G011082F00AtanDown * q11EdgeS005G011082F00AtanDown) := pow_two q11EdgeS005G011082F00AtanDown
  have hBridge8 : (q11EdgeS005G011082F00AtanDown ^ 2) = N3.frac (1196851560108204315121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G011082F00AtanDown ^ 2)) = N3.frac (-1196851560108204315121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1196851560108204315121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G011082F00AtanH0 = N3.frac (8944544869638046759798402756537592890148892175130682364046092403255436102826383213251823213724857298320920327202696103589173) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5b3be700a80134f1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G011082F00AtanH1 = N3.frac (2465600606999847779214018859065654451928207421672719054833283870532637761632834432218872731732962427) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c10cc7a22d01f1f9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1196851560108204315121 : Int) * (2465600606999847779214018859065654451928207421672719054833283870532637761632834432218872731732962427 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-2950957933091503359357174452843254403538397022577107912142267157907907461971526139897935390820287604484163682873960958667 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G011082F00AtanDown ^ 2)) * q11EdgeS005G011082F00AtanH1) = N3.frac (-2950957933091503359357174452843254403538397022577107912142267157907907461971526139897935390820287604484163682873960958667) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-2950957933091503359357174452843254403538397022577107912142267157907907461971526139897935390820287604484163682873960958667 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8944544869638046759798402756537592890148892175130682364046092403255436102826383213251823213724857298320920327202696103589173 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G011082F00AtanDown ^ 2)) * q11EdgeS005G011082F00AtanH1)) = N3.frac (8944544869638046759798402756537592890148892175130682364046092403255436102826383213251823213724857298320920327202696103589173) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8944544869638046759798402756537592890148892175130682364046092403255436102826383213251823213724857298320920327202696103589173 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8944544869638046759798402756537592890148892175130682364046092403255436102826383213251823213724857298320920327202696103589173 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G011082F00AtanDown ^ 2)) * q11EdgeS005G011082F00AtanH1)) = q11EdgeS005G011082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G011082F00AtanDown ^ 2) 0 5 q11EdgeS005G011082F00AtanH1 q11EdgeS005G011082F00AtanH0 q11EdgeS005G011082F00AtanH1_exact hBridge33
theorem q11EdgeS005G011082F00AtanP0_exact : (q11EdgeS005G011082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G011082F00AtanP0 := by
  have hBridge1 : q11EdgeS005G011082F00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G011082F00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G011082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_bf87a6fe85d86ae0 : q11EdgeS005G011082F00AtanP1 = N3.frac (1196851560108204315121) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G011082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082F00AtanP1_exact : (q11EdgeS005G011082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G011082F00AtanP1 := by
  have hBridge1 : q11EdgeS005G011082F00AtanP1 = N3.frac (1196851560108204315121) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_bf87a6fe85d86ae0
  have hBridge2 : q11EdgeS005G011082F00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G011082F00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G011082F00AtanDown = N3.frac (34595542489) (1099511627776) := by simp only [q11EdgeS005G011082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34595542489 : Int) * (34595542489 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1196851560108204315121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G011082F00AtanDown * q11EdgeS005G011082F00AtanDown) = N3.frac (1196851560108204315121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082F00AtanDown ^ 2) = (q11EdgeS005G011082F00AtanDown * q11EdgeS005G011082F00AtanDown) := pow_two q11EdgeS005G011082F00AtanDown
  have hBridge10 : (q11EdgeS005G011082F00AtanDown ^ 2) = N3.frac (1196851560108204315121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1196851560108204315121 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1196851560108204315121 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G011082F00AtanP0 * (q11EdgeS005G011082F00AtanDown ^ 2)) = N3.frac (1196851560108204315121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1196851560108204315121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1196851560108204315121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G011082F00AtanP0 * (q11EdgeS005G011082F00AtanDown ^ 2)) = q11EdgeS005G011082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082F00AtanDown ^ 2) 0 q11EdgeS005G011082F00AtanP0 q11EdgeS005G011082F00AtanP1 q11EdgeS005G011082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d9ff2dbf5d237778 : q11EdgeS005G011082F00AtanP2 = N3.frac (1432453656933442606714309051330804669244641) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G011082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082F00AtanP2_exact : (q11EdgeS005G011082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G011082F00AtanP2 := by
  have hBridge1 : q11EdgeS005G011082F00AtanP2 = N3.frac (1432453656933442606714309051330804669244641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d9ff2dbf5d237778
  have hBridge2 : q11EdgeS005G011082F00AtanP1 = N3.frac (1196851560108204315121) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_bf87a6fe85d86ae0
  have hBridge3 : q11EdgeS005G011082F00AtanDown = N3.frac (34595542489) (1099511627776) := by simp only [q11EdgeS005G011082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34595542489 : Int) * (34595542489 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1196851560108204315121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G011082F00AtanDown * q11EdgeS005G011082F00AtanDown) = N3.frac (1196851560108204315121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082F00AtanDown ^ 2) = (q11EdgeS005G011082F00AtanDown * q11EdgeS005G011082F00AtanDown) := pow_two q11EdgeS005G011082F00AtanDown
  have hBridge10 : (q11EdgeS005G011082F00AtanDown ^ 2) = N3.frac (1196851560108204315121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1196851560108204315121 : Int) * (1196851560108204315121 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (1432453656933442606714309051330804669244641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G011082F00AtanP1 * (q11EdgeS005G011082F00AtanDown ^ 2)) = N3.frac (1432453656933442606714309051330804669244641) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1432453656933442606714309051330804669244641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (1432453656933442606714309051330804669244641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G011082F00AtanP1 * (q11EdgeS005G011082F00AtanDown ^ 2)) = q11EdgeS005G011082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082F00AtanDown ^ 2) 1 q11EdgeS005G011082F00AtanP1 q11EdgeS005G011082F00AtanP2 q11EdgeS005G011082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f12d1fa6b389f93c : q11EdgeS005G011082F00AtanP3 = N3.frac (1714434394083493266907542312747676411450713555335405311804516561) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G011082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082F00AtanP3_exact : (q11EdgeS005G011082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G011082F00AtanP3 := by
  have hBridge1 : q11EdgeS005G011082F00AtanP3 = N3.frac (1714434394083493266907542312747676411450713555335405311804516561) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f12d1fa6b389f93c
  have hBridge2 : q11EdgeS005G011082F00AtanP2 = N3.frac (1432453656933442606714309051330804669244641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d9ff2dbf5d237778
  have hBridge3 : q11EdgeS005G011082F00AtanDown = N3.frac (34595542489) (1099511627776) := by simp only [q11EdgeS005G011082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34595542489 : Int) * (34595542489 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1196851560108204315121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G011082F00AtanDown * q11EdgeS005G011082F00AtanDown) = N3.frac (1196851560108204315121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082F00AtanDown ^ 2) = (q11EdgeS005G011082F00AtanDown * q11EdgeS005G011082F00AtanDown) := pow_two q11EdgeS005G011082F00AtanDown
  have hBridge10 : (q11EdgeS005G011082F00AtanDown ^ 2) = N3.frac (1196851560108204315121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1432453656933442606714309051330804669244641 : Int) * (1196851560108204315121 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1714434394083493266907542312747676411450713555335405311804516561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G011082F00AtanP2 * (q11EdgeS005G011082F00AtanDown ^ 2)) = N3.frac (1714434394083493266907542312747676411450713555335405311804516561) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1714434394083493266907542312747676411450713555335405311804516561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1714434394083493266907542312747676411450713555335405311804516561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G011082F00AtanP2 * (q11EdgeS005G011082F00AtanDown ^ 2)) = q11EdgeS005G011082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082F00AtanDown ^ 2) 2 q11EdgeS005G011082F00AtanP2 q11EdgeS005G011082F00AtanP3 q11EdgeS005G011082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f4c643455a4176af : q11EdgeS005G011082F00AtanP4 = N3.frac (2051923479261992886179479396215009869000179095601477632967340528285438331117507218881) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G011082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082F00AtanP4_exact : (q11EdgeS005G011082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G011082F00AtanP4 := by
  have hBridge1 : q11EdgeS005G011082F00AtanP4 = N3.frac (2051923479261992886179479396215009869000179095601477632967340528285438331117507218881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f4c643455a4176af
  have hBridge2 : q11EdgeS005G011082F00AtanP3 = N3.frac (1714434394083493266907542312747676411450713555335405311804516561) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f12d1fa6b389f93c
  have hBridge3 : q11EdgeS005G011082F00AtanDown = N3.frac (34595542489) (1099511627776) := by simp only [q11EdgeS005G011082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34595542489 : Int) * (34595542489 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1196851560108204315121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G011082F00AtanDown * q11EdgeS005G011082F00AtanDown) = N3.frac (1196851560108204315121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082F00AtanDown ^ 2) = (q11EdgeS005G011082F00AtanDown * q11EdgeS005G011082F00AtanDown) := pow_two q11EdgeS005G011082F00AtanDown
  have hBridge10 : (q11EdgeS005G011082F00AtanDown ^ 2) = N3.frac (1196851560108204315121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1714434394083493266907542312747676411450713555335405311804516561 : Int) * (1196851560108204315121 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (2051923479261992886179479396215009869000179095601477632967340528285438331117507218881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G011082F00AtanP3 * (q11EdgeS005G011082F00AtanDown ^ 2)) = N3.frac (2051923479261992886179479396215009869000179095601477632967340528285438331117507218881) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2051923479261992886179479396215009869000179095601477632967340528285438331117507218881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (2051923479261992886179479396215009869000179095601477632967340528285438331117507218881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G011082F00AtanP3 * (q11EdgeS005G011082F00AtanDown ^ 2)) = q11EdgeS005G011082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082F00AtanDown ^ 2) 3 q11EdgeS005G011082F00AtanP3 q11EdgeS005G011082F00AtanP4 q11EdgeS005G011082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e2573d79b1a530e5 : q11EdgeS005G011082F00AtanP5 = N3.frac (2455847817377370809287055742122417331480035733385437951387968011160482284705697241244837395551792044999601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G011082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082F00AtanP5_exact : (q11EdgeS005G011082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G011082F00AtanP5 := by
  have hBridge1 : q11EdgeS005G011082F00AtanP5 = N3.frac (2455847817377370809287055742122417331480035733385437951387968011160482284705697241244837395551792044999601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e2573d79b1a530e5
  have hBridge2 : q11EdgeS005G011082F00AtanP4 = N3.frac (2051923479261992886179479396215009869000179095601477632967340528285438331117507218881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f4c643455a4176af
  have hBridge3 : q11EdgeS005G011082F00AtanDown = N3.frac (34595542489) (1099511627776) := by simp only [q11EdgeS005G011082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34595542489 : Int) * (34595542489 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1196851560108204315121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G011082F00AtanDown * q11EdgeS005G011082F00AtanDown) = N3.frac (1196851560108204315121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082F00AtanDown ^ 2) = (q11EdgeS005G011082F00AtanDown * q11EdgeS005G011082F00AtanDown) := pow_two q11EdgeS005G011082F00AtanDown
  have hBridge10 : (q11EdgeS005G011082F00AtanDown ^ 2) = N3.frac (1196851560108204315121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2051923479261992886179479396215009869000179095601477632967340528285438331117507218881 : Int) * (1196851560108204315121 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (2455847817377370809287055742122417331480035733385437951387968011160482284705697241244837395551792044999601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G011082F00AtanP4 * (q11EdgeS005G011082F00AtanDown ^ 2)) = N3.frac (2455847817377370809287055742122417331480035733385437951387968011160482284705697241244837395551792044999601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2455847817377370809287055742122417331480035733385437951387968011160482284705697241244837395551792044999601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (2455847817377370809287055742122417331480035733385437951387968011160482284705697241244837395551792044999601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G011082F00AtanP4 * (q11EdgeS005G011082F00AtanDown ^ 2)) = q11EdgeS005G011082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082F00AtanDown ^ 2) 4 q11EdgeS005G011082F00AtanP4 q11EdgeS005G011082F00AtanP5 q11EdgeS005G011082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_476540e104705617 : q11EdgeS005G011082F00AtanP6 = N3.frac (2939285291616434692914396243588736267019824434651843193217471947632097002809854354108213281848176113716053686340957838923266721) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G011082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082F00AtanP6_exact : (q11EdgeS005G011082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G011082F00AtanP6 := by
  have hBridge1 : q11EdgeS005G011082F00AtanP6 = N3.frac (2939285291616434692914396243588736267019824434651843193217471947632097002809854354108213281848176113716053686340957838923266721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_476540e104705617
  have hBridge2 : q11EdgeS005G011082F00AtanP5 = N3.frac (2455847817377370809287055742122417331480035733385437951387968011160482284705697241244837395551792044999601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e2573d79b1a530e5
  have hBridge3 : q11EdgeS005G011082F00AtanDown = N3.frac (34595542489) (1099511627776) := by simp only [q11EdgeS005G011082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34595542489 : Int) * (34595542489 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1196851560108204315121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G011082F00AtanDown * q11EdgeS005G011082F00AtanDown) = N3.frac (1196851560108204315121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082F00AtanDown ^ 2) = (q11EdgeS005G011082F00AtanDown * q11EdgeS005G011082F00AtanDown) := pow_two q11EdgeS005G011082F00AtanDown
  have hBridge10 : (q11EdgeS005G011082F00AtanDown ^ 2) = N3.frac (1196851560108204315121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2455847817377370809287055742122417331480035733385437951387968011160482284705697241244837395551792044999601 : Int) * (1196851560108204315121 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (2939285291616434692914396243588736267019824434651843193217471947632097002809854354108213281848176113716053686340957838923266721 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G011082F00AtanP5 * (q11EdgeS005G011082F00AtanDown ^ 2)) = N3.frac (2939285291616434692914396243588736267019824434651843193217471947632097002809854354108213281848176113716053686340957838923266721) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2939285291616434692914396243588736267019824434651843193217471947632097002809854354108213281848176113716053686340957838923266721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (2939285291616434692914396243588736267019824434651843193217471947632097002809854354108213281848176113716053686340957838923266721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G011082F00AtanP5 * (q11EdgeS005G011082F00AtanDown ^ 2)) = q11EdgeS005G011082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082F00AtanDown ^ 2) 5 q11EdgeS005G011082F00AtanP5 q11EdgeS005G011082F00AtanP6 q11EdgeS005G011082F00AtanP5_exact hBridge19
def q11EdgeS005G011082F00AtanSeries : QI := ⟨((4863191793935337685283225424902912071601213403822298468242812934876977923448011840481179662918207885451473255784527555903051862500059323910917267280593175788351 : Rat) / (45045 * 2 ^ 520)), ((4863191794075956849436894447475821333649483261084796978795928688813254087328261688009915543246610703923452997597067234696700736569775620967363326661469012149441 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G011082F00AtanShifted : QI := ⟨((9952206233775110150839679007203637472445366885882223306804472208132925727231649721866867858341054594945572160969091388596213025472481796085964013611032263267845793737207513359 : Rat) / (4295825958251953125 * 2 ^ 520)), ((9952206233788520639379210851139909227602260589153117280087197219050947287897098544917199191184499087944258960144290638722872898504387058525843158218156539855461636418347138801 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G011082F00AtanPositive : QI := ⟨((13209166744671976290593757776725489229327172224778809277800585107621669866287603107691406756515388263542417865853562455687356316955345036881260613760458404288023283313798873359 : Rat) / (4295825958251953125 * 2 ^ 520)), ((13209166744685386779207014560628101839751437992996502852989109439021696353674189360579683262788357039203463115683171882193447035330513271020444854028137384640682717757570219761 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G011082F00AtanValue : QI := ⟨((984987741979 : Rat) / 1099511627776), ((984987741981 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_e22a366284ac380f : q11EdgeS005G011082F00AtanSeries.lo = N3.frac (4863191793935337685283225424902912071601213403822298468242812934876977923448011840481179662918207885451473255784527555903051862500059323910917267280593175788351) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G011082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c8f7db81e1b11238 : q11EdgeS005G011082F00AtanSeries.hi = N3.frac (4863191794075956849436894447475821333649483261084796978795928688813254087328261688009915543246610703923452997597067234696700736569775620967363326661469012149441) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G011082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082F00AtanSeries_exact : atser q11EdgeS005G011082F00AtanRatio = q11EdgeS005G011082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G011082F00AtanRatio q11EdgeS005G011082F00AtanDown q11EdgeS005G011082F00AtanUp q11EdgeS005G011082F00AtanH0 q11EdgeS005G011082F00AtanP6 q11EdgeS005G011082F00AtanSeries
    q11EdgeS005G011082F00AtanDown_exact q11EdgeS005G011082F00AtanUp_exact q11EdgeS005G011082F00AtanH0_exact q11EdgeS005G011082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G011082F00AtanDown = N3.frac (34595542489) (1099511627776) := by simp only [q11EdgeS005G011082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G011082F00AtanUp = N3.frac (17297771245) (549755813888) := by simp only [q11EdgeS005G011082F00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G011082F00AtanH0 = N3.frac (8944544869638046759798402756537592890148892175130682364046092403255436102826383213251823213724857298320920327202696103589173) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5b3be700a80134f1
  have hBridge7 : q11EdgeS005G011082F00AtanP6 = N3.frac (2939285291616434692914396243588736267019824434651843193217471947632097002809854354108213281848176113716053686340957838923266721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_476540e104705617
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (34595542489 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G011082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (34595542489 : Int) * (8944544869638046759798402756537592890148892175130682364046092403255436102826383213251823213724857298320920327202696103589173 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (309441382082330012729574419638131017356930308781013150852919555691243561615554713444249797847134828619523147537324655567073979921871597 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G011082F00AtanDown * q11EdgeS005G011082F00AtanH0) = N3.frac (309441382082330012729574419638131017356930308781013150852919555691243561615554713444249797847134828619523147537324655567073979921871597) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (34595542489 : Int) * (2939285291616434692914396243588736267019824434651843193217471947632097002809854354108213281848176113716053686340957838923266721 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (101686169193409121909413662484856119367499585634318245113120487381471794800877868695452344296052709189218630987213685857427491857035208569 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G011082F00AtanDown * q11EdgeS005G011082F00AtanP6) = N3.frac (101686169193409121909413662484856119367499585634318245113120487381471794800877868695452344296052709189218630987213685857427491857035208569) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (101686169193409121909413662484856119367499585634318245113120487381471794800877868695452344296052709189218630987213685857427491857035208569 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (101686169193409121909413662484856119367499585634318245113120487381471794800877868695452344296052709189218630987213685857427491857035208569 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G011082F00AtanDown * q11EdgeS005G011082F00AtanP6) / (13 : Rat)) = N3.frac (101686169193409121909413662484856119367499585634318245113120487381471794800877868695452344296052709189218630987213685857427491857035208569) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((309441382082330012729574419638131017356930308781013150852919555691243561615554713444249797847134828619523147537324655567073979921871597 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (101686169193409121909413662484856119367499585634318245113120487381471794800877868695452344296052709189218630987213685857427491857035208569 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4863191793935337685283225424902912071601213403822298468242812934876977923448011840481179662918207885451473255784527555903051862500059323910917267280593175788351 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G011082F00AtanDown * q11EdgeS005G011082F00AtanH0) - ((q11EdgeS005G011082F00AtanDown * q11EdgeS005G011082F00AtanP6) / (13 : Rat))) = N3.frac (4863191793935337685283225424902912071601213403822298468242812934876977923448011840481179662918207885451473255784527555903051862500059323910917267280593175788351) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((309441382082330012729574419638131017356930308781013150852919555691243561615554713444249797847134828619523147537324655567073979921871597 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (101686169193409121909413662484856119367499585634318245113120487381471794800877868695452344296052709189218630987213685857427491857035208569 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4863191793935337685987910577413237286433450084842351375459585063322803362081936818034779200888291515510958001756172830584336975241450166902889785849847171171521 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G011082F00AtanDown * q11EdgeS005G011082F00AtanH0) + ((q11EdgeS005G011082F00AtanDown * q11EdgeS005G011082F00AtanP6) / (13 : Rat))) = N3.frac (4863191793935337685987910577413237286433450084842351375459585063322803362081936818034779200888291515510958001756172830584336975241450166902889785849847171171521) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((17297771245 : Int) * 1099511627776 - (34595542489 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G011082F00AtanUp - q11EdgeS005G011082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((4863191793935337685987910577413237286433450084842351375459585063322803362081936818034779200888291515510958001756172830584336975241450166902889785849847171171521 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4863191794075956849436894447475821333649483261084796978795928688813254087328261688009915543246610703923452997597067234696700736569775620967363326661469012149441 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G011082F00AtanDown * q11EdgeS005G011082F00AtanH0) + ((q11EdgeS005G011082F00AtanDown * q11EdgeS005G011082F00AtanP6) / (13 : Rat))) + (q11EdgeS005G011082F00AtanUp - q11EdgeS005G011082F00AtanDown)) = N3.frac (4863191794075956849436894447475821333649483261084796978795928688813254087328261688009915543246610703923452997597067234696700736569775620967363326661469012149441) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G011082F00AtanSeries.lo = N3.frac (4863191793935337685283225424902912071601213403822298468242812934876977923448011840481179662918207885451473255784527555903051862500059323910917267280593175788351) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e22a366284ac380f
  have hBridge52 : q11EdgeS005G011082F00AtanSeries.hi = N3.frac (4863191794075956849436894447475821333649483261084796978795928688813254087328261688009915543246610703923452997597067234696700736569775620967363326661469012149441) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c8f7db81e1b11238
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (4863191793935337685283225424902912071601213403822298468242812934876977923448011840481179662918207885451473255784527555903051862500059323910917267280593175788351 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (4863191793935337685283225424902912071601213403822298468242812934876977923448011840481179662918207885451473255784527555903051862500059323910917267280593175788351 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G011082F00AtanDown * q11EdgeS005G011082F00AtanH0) - ((q11EdgeS005G011082F00AtanDown * q11EdgeS005G011082F00AtanP6) / (13 : Rat))) = q11EdgeS005G011082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (4863191794075956849436894447475821333649483261084796978795928688813254087328261688009915543246610703923452997597067234696700736569775620967363326661469012149441 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (4863191794075956849436894447475821333649483261084796978795928688813254087328261688009915543246610703923452997597067234696700736569775620967363326661469012149441 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G011082F00AtanDown * q11EdgeS005G011082F00AtanH0) + ((q11EdgeS005G011082F00AtanDown * q11EdgeS005G011082F00AtanP6) / (13 : Rat))) + (q11EdgeS005G011082F00AtanUp - q11EdgeS005G011082F00AtanDown)) = q11EdgeS005G011082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_4f577c01cd6c6b44 : q11EdgeS005G011082F00AtanShifted.lo = N3.frac (9952206233775110150839679007203637472445366885882223306804472208132925727231649721866867858341054594945572160969091388596213025472481796085964013611032263267845793737207513359) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G011082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cf7fe5885401d6d9 : q11EdgeS005G011082F00AtanShifted.hi = N3.frac (9952206233788520639379210851139909227602260589153117280087197219050947287897098544917199191184499087944258960144290638722872898504387058525843158218156539855461636418347138801) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G011082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082F00AtanShifted_exact : atanS q11EdgeS005G011082F00AtanReduced = q11EdgeS005G011082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G011082F00AtanReduced q11EdgeS005G011082F00AtanRatio q11EdgeS005G011082F00AtanIndex q11EdgeS005G011082F00AtanSeries q11EdgeS005G011082F00AtanShifted
    q11EdgeS005G011082F00AtanIndex_exact q11EdgeS005G011082F00AtanRatio_exact q11EdgeS005G011082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G011082F00AtanSeries.lo = N3.frac (4863191793935337685283225424902912071601213403822298468242812934876977923448011840481179662918207885451473255784527555903051862500059323910917267280593175788351) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e22a366284ac380f
  have hBridge9 : q11EdgeS005G011082F00AtanSeries.hi = N3.frac (4863191794075956849436894447475821333649483261084796978795928688813254087328261688009915543246610703923452997597067234696700736569775620967363326661469012149441) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c8f7db81e1b11238
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (4863191793935337685283225424902912071601213403822298468242812934876977923448011840481179662918207885451473255784527555903051862500059323910917267280593175788351 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (9952206233775110150839679007203637472445366885882223306804472208132925727231649721866867858341054594945572160969091388596213025472481796085964013611032263267845793737207513359 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G011082F00AtanSeries.lo) = N3.frac (9952206233775110150839679007203637472445366885882223306804472208132925727231649721866867858341054594945572160969091388596213025472481796085964013611032263267845793737207513359) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (4863191794075956849436894447475821333649483261084796978795928688813254087328261688009915543246610703923452997597067234696700736569775620967363326661469012149441 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (9952206233788520639379210851139909227602260589153117280087197219050947287897098544917199191184499087944258960144290638722872898504387058525843158218156539855461636418347138801 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G011082F00AtanSeries.hi) = N3.frac (9952206233788520639379210851139909227602260589153117280087197219050947287897098544917199191184499087944258960144290638722872898504387058525843158218156539855461636418347138801) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G011082F00AtanShifted.lo = N3.frac (9952206233775110150839679007203637472445366885882223306804472208132925727231649721866867858341054594945572160969091388596213025472481796085964013611032263267845793737207513359) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4f577c01cd6c6b44
  have hBridge21 : q11EdgeS005G011082F00AtanShifted.hi = N3.frac (9952206233788520639379210851139909227602260589153117280087197219050947287897098544917199191184499087944258960144290638722872898504387058525843158218156539855461636418347138801) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cf7fe5885401d6d9
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (9952206233775110150839679007203637472445366885882223306804472208132925727231649721866867858341054594945572160969091388596213025472481796085964013611032263267845793737207513359 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (9952206233775110150839679007203637472445366885882223306804472208132925727231649721866867858341054594945572160969091388596213025472481796085964013611032263267845793737207513359 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G011082F00AtanSeries.lo) = q11EdgeS005G011082F00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (9952206233788520639379210851139909227602260589153117280087197219050947287897098544917199191184499087944258960144290638722872898504387058525843158218156539855461636418347138801 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (9952206233788520639379210851139909227602260589153117280087197219050947287897098544917199191184499087944258960144290638722872898504387058525843158218156539855461636418347138801 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G011082F00AtanSeries.hi) = q11EdgeS005G011082F00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G011082F00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_4ea5deb1acf52255 : q11EdgeS005G011082F00AtanPositive.lo = N3.frac (13209166744671976290593757776725489229327172224778809277800585107621669866287603107691406756515388263542417865853562455687356316955345036881260613760458404288023283313798873359) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G011082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3fb3af9522f2d265 : q11EdgeS005G011082F00AtanPositive.hi = N3.frac (13209166744685386779207014560628101839751437992996502852989109439021696353674189360579683262788357039203463115683171882193447035330513271020444854028137384640682717757570219761) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G011082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082F00AtanPositive_exact : atanP q11EdgeS005G011082F00AtanMagnitude = q11EdgeS005G011082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G011082F00AtanMagnitude q11EdgeS005G011082F00AtanReduced q11EdgeS005G011082F00AtanShifted q11EdgeS005G011082F00AtanPositive
    q11EdgeS005G011082F00AtanReduced_exact q11EdgeS005G011082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G011082F00AtanMagnitude = N3.frac (1062646727567508632349) (850490831612500000000) := by simp only [q11EdgeS005G011082F00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (850490831612500000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 850490831612500000000 < (1062646727567508632349 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G011082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G011082F00AtanShifted.lo = N3.frac (9952206233775110150839679007203637472445366885882223306804472208132925727231649721866867858341054594945572160969091388596213025472481796085964013611032263267845793737207513359) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4f577c01cd6c6b44
  have hBridge24 : q11EdgeS005G011082F00AtanShifted.hi = N3.frac (9952206233788520639379210851139909227602260589153117280087197219050947287897098544917199191184499087944258960144290638722872898504387058525843158218156539855461636418347138801) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cf7fe5885401d6d9
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (9952206233788520639379210851139909227602260589153117280087197219050947287897098544917199191184499087944258960144290638722872898504387058525843158218156539855461636418347138801 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (13209166744671976290593757776725489229327172224778809277800585107621669866287603107691406756515388263542417865853562455687356316955345036881260613760458404288023283313798873359 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G011082F00AtanShifted.hi) = N3.frac (13209166744671976290593757776725489229327172224778809277800585107621669866287603107691406756515388263542417865853562455687356316955345036881260613760458404288023283313798873359) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (9952206233775110150839679007203637472445366885882223306804472208132925727231649721866867858341054594945572160969091388596213025472481796085964013611032263267845793737207513359 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (13209166744685386779207014560628101839751437992996502852989109439021696353674189360579683262788357039203463115683171882193447035330513271020444854028137384640682717757570219761 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G011082F00AtanShifted.lo) = N3.frac (13209166744685386779207014560628101839751437992996502852989109439021696353674189360579683262788357039203463115683171882193447035330513271020444854028137384640682717757570219761) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G011082F00AtanPositive.lo = N3.frac (13209166744671976290593757776725489229327172224778809277800585107621669866287603107691406756515388263542417865853562455687356316955345036881260613760458404288023283313798873359) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4ea5deb1acf52255
  have hBridge46 : q11EdgeS005G011082F00AtanPositive.hi = N3.frac (13209166744685386779207014560628101839751437992996502852989109439021696353674189360579683262788357039203463115683171882193447035330513271020444854028137384640682717757570219761) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3fb3af9522f2d265
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (13209166744671976290593757776725489229327172224778809277800585107621669866287603107691406756515388263542417865853562455687356316955345036881260613760458404288023283313798873359 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (13209166744671976290593757776725489229327172224778809277800585107621669866287603107691406756515388263542417865853562455687356316955345036881260613760458404288023283313798873359 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G011082F00AtanShifted.hi) = q11EdgeS005G011082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (13209166744685386779207014560628101839751437992996502852989109439021696353674189360579683262788357039203463115683171882193447035330513271020444854028137384640682717757570219761 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (13209166744685386779207014560628101839751437992996502852989109439021696353674189360579683262788357039203463115683171882193447035330513271020444854028137384640682717757570219761 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G011082F00AtanShifted.lo) = q11EdgeS005G011082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G011082F00AtanValue_exact : atanI q11EdgeS005G011082F00AtanArgument = q11EdgeS005G011082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G011082F00AtanArgument q11EdgeS005G011082F00AtanMagnitude q11EdgeS005G011082F00AtanPositive q11EdgeS005G011082F00AtanValue
    q11EdgeS005G011082F00AtanMagnitude_exact q11EdgeS005G011082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G011082F00AtanArgument = N3.frac (1062646727567508632349) (850490831612500000000) := by simp only [q11EdgeS005G011082F00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (850490831612500000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 850490831612500000000 ≤ (1062646727567508632349 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G011082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G011082F00AtanPositive.lo = N3.frac (13209166744671976290593757776725489229327172224778809277800585107621669866287603107691406756515388263542417865853562455687356316955345036881260613760458404288023283313798873359) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4ea5deb1acf52255
  have hBridge10 : q11EdgeS005G011082F00AtanPositive.hi = N3.frac (13209166744685386779207014560628101839751437992996502852989109439021696353674189360579683262788357039203463115683171882193447035330513271020444854028137384640682717757570219761) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3fb3af9522f2d265
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (984987741979 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (13209166744671976290593757776725489229327172224778809277800585107621669866287603107691406756515388263542417865853562455687356316955345036881260613760458404288023283313798873359 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2209367868729297589966100885599340797124215824268867482895124743436624757977114584284141229227964538682132481303665378013785777530171310937768852822742609743018649228970819584 rfl
  have hInt13 : (13209166744671976290593757776725489229327172224778809277800585107621669866287603107691406756515388263542417865853562455687356316955345036881260613760458404288023283313798873359 : Int) * 1099511627776 < ((984987741979 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 12535620124538873463508312103760579584035648272132117861332361224152409927927741948187548901654070737204036587348928961847233354580769442070949499703601582256981350771029180415 rfl
  have hBridge14 : (rdn q11EdgeS005G011082F00AtanPositive.lo) = N3.frac (984987741979) 1099511627776 := root129_rdn_cert (984987741979 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((984987741981 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (13209166744685386779207014560628101839751437992996502852989109439021696353674189360579683262788357039203463115683171882193447035330513271020444854028137384640682717757570219761 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2209368039894605937927953042968421198635740907779315831692830931788573173085540931182624613443562336542410592676717177159185621641188719410652149268895713577612876039151681535 rfl
  have hInt17 : (13209166744685386779207014560628101839751437992996502852989109439021696353674189360579683262788357039203463115683171882193447035330513271020444854028137384640682717757570219761 : Int) * 1099511627776 ≤ (984987741981 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 12535619953373565115546459946391499182524123188621669512534655035800461512819315601289065517438472939343758475975877162701833510469752033598066203257448478422387123960848318464 rfl
  have hBridge18 : (rup q11EdgeS005G011082F00AtanPositive.hi) = N3.frac (984987741981) 1099511627776 := root129_rup_cert (984987741981 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G011082F00AtanValue.lo = N3.frac (984987741979) (1099511627776) := by simp only [q11EdgeS005G011082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G011082F00AtanValue.hi = N3.frac (984987741981) (1099511627776) := by simp only [q11EdgeS005G011082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (984987741979 : Int) * 1099511627776 = (984987741979 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G011082F00AtanPositive.lo) = q11EdgeS005G011082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (984987741981 : Int) * 1099511627776 = (984987741981 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G011082F00AtanPositive.hi) = q11EdgeS005G011082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G011082F00 : EV := ⟨⟨((477012689143 : Rat) / 1099511627776), ((119253172287 : Rat) / 274877906944)⟩, ⟨((1299175783953 : Rat) / 2199023255552), ((324793945989 : Rat) / 549755813888)⟩, ⟨((984987741979 : Rat) / 1099511627776), ((984987741981 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G011082F00AtU_exact : edge q11EdgeS005G011082F00U q11EdgeS005G011082Y = q11EdgeS005G011082F00 := by
  refine q11Edge082_exact q11EdgeS005G011082F00U q11EdgeS005G011082Y q11EdgeS005G011082F00LogArgument q11EdgeS005G011082F00AtanArgument q11EdgeS005G011082F00LogValue q11EdgeS005G011082F00AtanValue q11EdgeS005G011082F00
    q11EdgeS005G011082F00LogArgument_exact q11EdgeS005G011082F00AtanArgument_exact q11EdgeS005G011082F00LogValue_exact q11EdgeS005G011082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G011082F00U = N3.frac (1062646727567508632349) (753885727751597005000) := by simp only [q11EdgeS005G011082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 753885727751597005000 ≤ (1062646727567508632349 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G011082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (150777145550319401 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 150777145550319401 ≤ (170098166322500000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G011082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G011082F00LogValue.lo = N3.frac (1299175783953) (1099511627776) := by simp only [q11EdgeS005G011082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G011082F00LogValue.hi = N3.frac (324793945989) (274877906944) := by simp only [q11EdgeS005G011082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (1299175783953 : Int) * (2199023255552 : Int) = (1299175783953 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082F00LogValue.lo) = N3.frac (1299175783953) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (324793945989 : Int) * (549755813888 : Int) = (324793945989 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082F00LogValue.hi) = N3.frac (324793945989) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G011082F00AtanValue.lo = N3.frac (984987741979) (1099511627776) := by simp only [q11EdgeS005G011082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G011082F00AtanValue.hi = N3.frac (984987741981) (1099511627776) := by simp only [q11EdgeS005G011082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((1299175783953 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-899847471599 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082F00LogValue.lo) - (1 : Rat)) = N3.frac (-899847471599) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (753885727751597005000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1657812247354505599102232821760000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (1062646727567508632349 : Int) * (-899847471599 : Int) * (1657812247354505599102232821760000 : Int) = (-956219971004574014402854110156051 : Int) * 753885727751597005000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G011082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082F00LogValue.lo) - (1 : Rat))) = N3.frac (-956219971004574014402854110156051) (1657812247354505599102232821760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (150777145550319401 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (5180663272982829997194477568 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (170098166322500000 : Int) * (984987741979 : Int) * (5180663272982829997194477568 : Int) = (5235769023773989290694609375 : Int) * 150777145550319401 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G011082Y * q11EdgeS005G011082F00AtanValue.lo) = N3.frac (5235769023773989290694609375) (5180663272982829997194477568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1657812247354505599102232821760000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (5180663272982829997194477568 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (1657812247354505599102232821760000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-956219971004574014402854110156051 : Int) * 5180663272982829997194477568 + (5235769023773989290694609375 : Int) * 1657812247354505599102232821760000) * (1657812247354505599102232821760000 : Int) = (719226116603102558619420889843949 : Int) * 1657812247354505599102232821760000 * 5180663272982829997194477568 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G011082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G011082Y * q11EdgeS005G011082F00AtanValue.lo)) = N3.frac (719226116603102558619420889843949) (1657812247354505599102232821760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((324793945989 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-224961867899 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082F00LogValue.hi) - (1 : Rat)) = N3.frac (-224961867899) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (753885727751597005000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (414453061838626399775558205440000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (1062646727567508632349 : Int) * (-224961867899 : Int) * (414453061838626399775558205440000 : Int) = (-239054992750346518555037896064751 : Int) * 753885727751597005000 * 549755813888 := by decide +kernel
  have hBridge67 : (q11EdgeS005G011082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082F00LogValue.hi) - (1 : Rat))) = N3.frac (-239054992750346518555037896064751) (414453061838626399775558205440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (150777145550319401 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (5180663272982829997194477568 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (170098166322500000 : Int) * (984987741981 : Int) * (5180663272982829997194477568 : Int) = (5235769023784620426089765625 : Int) * 150777145550319401 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G011082Y * q11EdgeS005G011082F00AtanValue.hi) = N3.frac (5235769023784620426089765625) (5180663272982829997194477568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (414453061838626399775558205440000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (5180663272982829997194477568 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (414453061838626399775558205440000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-239054992750346518555037896064751 : Int) * 5180663272982829997194477568 + (5235769023784620426089765625 : Int) * 414453061838626399775558205440000) * (414453061838626399775558205440000 : Int) = (179806529152423115532143353935249 : Int) * 414453061838626399775558205440000 * 5180663272982829997194477568 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G011082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G011082Y * q11EdgeS005G011082F00AtanValue.hi)) = N3.frac (179806529152423115532143353935249) (414453061838626399775558205440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1657812247354505599102232821760000 : Nat) := by decide +kernel
  have hInt79 : (477012689143 : Int) * 1657812247354505599102232821760000 ≤ (719226116603102558619420889843949 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (719226116603102558619420889843949 : Int) * 1099511627776 < ((477012689143 : Int)+1) * 1657812247354505599102232821760000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G011082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G011082Y * q11EdgeS005G011082F00AtanValue.lo))) = N3.frac (477012689143) 1099511627776 := root129_rdn_cert (477012689143 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (414453061838626399775558205440000 : Nat) := by decide +kernel
  have hInt83 : ((477012689148 : Int)-1) * 414453061838626399775558205440000 < (179806529152423115532143353935249 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (179806529152423115532143353935249 : Int) * 1099511627776 ≤ (477012689148 : Int) * 414453061838626399775558205440000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G011082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G011082Y * q11EdgeS005G011082F00AtanValue.hi))) = N3.frac (477012689148) 1099511627776 := root129_rup_cert (477012689148 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G011082F00.g.lo = N3.frac (477012689143) (1099511627776) := by simp only [q11EdgeS005G011082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (477012689143 : Int) * 1099511627776 = (477012689143 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G011082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G011082Y * q11EdgeS005G011082F00AtanValue.lo))) = q11EdgeS005G011082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G011082F00.g.hi = N3.frac (119253172287) (274877906944) := by simp only [q11EdgeS005G011082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (477012689148 : Int) * 274877906944 = (119253172287 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G011082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G011082Y * q11EdgeS005G011082F00AtanValue.hi))) = q11EdgeS005G011082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G011082F00.l.lo = N3.frac (1299175783953) (2199023255552) := by simp only [q11EdgeS005G011082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1299175783953 : Int) * 2199023255552 = (1299175783953 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082F00LogValue.lo) = q11EdgeS005G011082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G011082F00.l.hi = N3.frac (324793945989) (549755813888) := by simp only [q11EdgeS005G011082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (324793945989 : Int) * 549755813888 = (324793945989 : Int) * 549755813888 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082F00LogValue.hi) = q11EdgeS005G011082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G011082F00.a.lo = N3.frac (984987741979) (1099511627776) := by simp only [q11EdgeS005G011082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (984987741979 : Int) * 1099511627776 = (984987741979 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G011082F00AtanValue.lo = q11EdgeS005G011082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G011082F00.a.hi = N3.frac (984987741981) (1099511627776) := by simp only [q11EdgeS005G011082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (984987741981 : Int) * 1099511627776 = (984987741981 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G011082F00AtanValue.hi = q11EdgeS005G011082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G011082F00_exact : edge (q11EdgeS005G011082X + frequencyEdge 0) q11EdgeS005G011082Y = q11EdgeS005G011082F00 := by
  rw [q11EdgeS005G011082F00U_exact]
  exact q11EdgeS005G011082F00AtU_exact

end Li2Lean.P0.Q11Data
end
