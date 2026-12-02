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

def q11EdgeS005G011082F04U : Rat := ((4078189638573896652349 : Rat) / 753885727751597005000)
def q11EdgeS005G011082F04LogArgument : Rat := ((17354965382828411635464673936901388967217801 : Rat) / 568343690507555038615793327924970025000000)
def q11EdgeS005G011082F04AtanArgument : Rat := ((4078189638573896652349 : Rat) / 850490831612500000000)
theorem q11EdgeS005G011082F04U_exact : q11EdgeS005G011082X + frequencyEdge 4 = q11EdgeS005G011082F04U := by
  have hBridge1 : q11EdgeS005G011082X = N3.frac (685703863691710129849) (753885727751597005000) := by simp only [q11EdgeS005G011082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (753885727751597005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (753885727751597005000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((685703863691710129849 : Int) * 2 + (9 : Int) * 753885727751597005000) * (753885727751597005000 : Int) = (4078189638573896652349 : Int) * 753885727751597005000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G011082X + frequencyEdge 4) = N3.frac (4078189638573896652349) (753885727751597005000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G011082F04U = N3.frac (4078189638573896652349) (753885727751597005000) := by simp only [q11EdgeS005G011082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (753885727751597005000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (753885727751597005000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (4078189638573896652349 : Int) * 753885727751597005000 = (4078189638573896652349 : Int) * 753885727751597005000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G011082X + frequencyEdge 4) = q11EdgeS005G011082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G011082F04LogArgument_exact : q11EdgeS005G011082F04U ^ 2 + q11EdgeS005G011082Y ^ 2 = q11EdgeS005G011082F04LogArgument := by
  have hBridge1 : q11EdgeS005G011082F04U = N3.frac (4078189638573896652349) (753885727751597005000) := by simp only [q11EdgeS005G011082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (753885727751597005000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (753885727751597005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (568343690507555038615793327924970025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (4078189638573896652349 : Int) * (4078189638573896652349 : Int) * (568343690507555038615793327924970025000000 : Int) = (16631630728171489806114517686901388967217801 : Int) * 753885727751597005000 * 753885727751597005000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G011082F04U * q11EdgeS005G011082F04U) = N3.frac (16631630728171489806114517686901388967217801) (568343690507555038615793327924970025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082F04U ^ 2) = (q11EdgeS005G011082F04U * q11EdgeS005G011082F04U) := pow_two q11EdgeS005G011082F04U
  have hBridge8 : (q11EdgeS005G011082F04U ^ 2) = N3.frac (16631630728171489806114517686901388967217801) (568343690507555038615793327924970025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((16631630728171489806114517686901388967217801 : Int) * 22733747620302201544631733116998801 + (28933386186276873174006250000000000 : Int) * 568343690507555038615793327924970025000000) * (568343690507555038615793327924970025000000 : Int) = (17354965382828411635464673936901388967217801 : Int) * 568343690507555038615793327924970025000000 * 22733747620302201544631733116998801 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G011082F04U ^ 2) + (q11EdgeS005G011082Y ^ 2)) = N3.frac (17354965382828411635464673936901388967217801) (568343690507555038615793327924970025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G011082F04LogArgument = N3.frac (17354965382828411635464673936901388967217801) (568343690507555038615793327924970025000000) := by simp only [q11EdgeS005G011082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (568343690507555038615793327924970025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (568343690507555038615793327924970025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (17354965382828411635464673936901388967217801 : Int) * 568343690507555038615793327924970025000000 = (17354965382828411635464673936901388967217801 : Int) * 568343690507555038615793327924970025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G011082F04U ^ 2) + (q11EdgeS005G011082Y ^ 2)) = q11EdgeS005G011082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G011082F04AtanArgument_exact : q11EdgeS005G011082F04U / q11EdgeS005G011082Y = q11EdgeS005G011082F04AtanArgument := by
  have hBridge1 : q11EdgeS005G011082F04U = N3.frac (4078189638573896652349) (753885727751597005000) := by simp only [q11EdgeS005G011082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G011082Y = N3.frac (170098166322500000) (150777145550319401) := by simp only [q11EdgeS005G011082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (753885727751597005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (150777145550319401 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (850490831612500000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (170098166322500000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (4078189638573896652349 : Int) * 150777145550319401 * (850490831612500000000 : Int) = (4078189638573896652349 : Int) * 753885727751597005000 * (170098166322500000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G011082F04U / q11EdgeS005G011082Y) = N3.frac (4078189638573896652349) (850490831612500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G011082F04AtanArgument = N3.frac (4078189638573896652349) (850490831612500000000) := by simp only [q11EdgeS005G011082F04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (850490831612500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (850490831612500000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4078189638573896652349 : Int) * 850490831612500000000 = (4078189638573896652349 : Int) * 850490831612500000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G011082F04U / q11EdgeS005G011082Y) = q11EdgeS005G011082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G011082F04LogK : Int := 5
def q11EdgeS005G011082F04LogDown : Rat := ((1049210328009 : Rat) / 1099511627776)
def q11EdgeS005G011082F04LogUp : Rat := ((524605164005 : Rat) / 549755813888)
def q11EdgeS005G011082F04LogY : Rat := ((-50301299767 : Rat) / 2148721955785)
theorem q11EdgeS005G011082F04LogK_exact : logRed q11EdgeS005G011082F04LogArgument = q11EdgeS005G011082F04LogK := by
  have hBridge1 : q11EdgeS005G011082F04LogArgument = N3.frac (17354965382828411635464673936901388967217801) (568343690507555038615793327924970025000000) := by simp only [q11EdgeS005G011082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (568343690507555038615793327924970025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-216697571109551339634207849151682057377799 : Int) * 17354965382828411635464673936901388967217801 + (6617085590922504102337806347373403042128503 : Int) * 568343690507555038615793327924970025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G011082F04LogArgument.num = (17354965382828411635464673936901388967217801 : Int) ∧ q11EdgeS005G011082F04LogArgument.den = (568343690507555038615793327924970025000000 : Nat) := N3.canonical hInt2 (-216697571109551339634207849151682057377799) (6617085590922504102337806347373403042128503) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 17354965382828411635464673936901388967217801 := by decide +kernel
  have hInt6 : (17354965382828411635464673936901388967217801 : Nat) < 2 ^ (143 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 17354965382828411635464673936901388967217801 = 143 := N3.log2 hInt5 hInt6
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
  have hInt21 : (17354965382828411635464673936901388967217801 : Int) * 1 * (18186998096241761235705386493599040800000000 : Int) = (17354965382828411635464673936901388967217801 : Int) * 568343690507555038615793327924970025000000 * (32 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G011082F04LogArgument / pow2z (5 : Int)) = N3.frac (17354965382828411635464673936901388967217801) (18186998096241761235705386493599040800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (17354965382828411635464673936901388967217801 : Int) * 3 ≤ (4 : Int) * 18186998096241761235705386493599040800000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G011082F04LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (18186998096241761235705386493599040800000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 18186998096241761235705386493599040800000000 ≤ (17354965382828411635464673936901388967217801 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G011082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (143 : Int) - 138 = 5 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G011082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G011082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 17354965382828411635464673936901388967217801 : Int) - (Nat.log2 568343690507555038615793327924970025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G011082F04LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS005G011082F04LogDown_exact : rdn (q11EdgeS005G011082F04LogArgument / pow2z q11EdgeS005G011082F04LogK) = q11EdgeS005G011082F04LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 5) = 32 := by decide +kernel
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G011082F04LogK = pow2z (5 : Int) := by simp only [q11EdgeS005G011082F04LogK]
  have hBridge8 : pow2z q11EdgeS005G011082F04LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082F04LogArgument = N3.frac (17354965382828411635464673936901388967217801) (568343690507555038615793327924970025000000) := by simp only [q11EdgeS005G011082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (568343690507555038615793327924970025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (18186998096241761235705386493599040800000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (17354965382828411635464673936901388967217801 : Int) * 1 * (18186998096241761235705386493599040800000000 : Int) = (17354965382828411635464673936901388967217801 : Int) * 568343690507555038615793327924970025000000 * (32 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G011082F04LogArgument / pow2z q11EdgeS005G011082F04LogK) = N3.frac (17354965382828411635464673936901388967217801) (18186998096241761235705386493599040800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (18186998096241761235705386493599040800000000 : Nat) := by decide +kernel
  have hInt17 : (1049210328009 : Int) * 18186998096241761235705386493599040800000000 ≤ (17354965382828411635464673936901388967217801 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (17354965382828411635464673936901388967217801 : Int) * 1099511627776 < ((1049210328009 : Int)+1) * 18186998096241761235705386493599040800000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G011082F04LogArgument / pow2z q11EdgeS005G011082F04LogK)) = N3.frac (1049210328009) 1099511627776 := root129_rdn_cert (1049210328009 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G011082F04LogDown = N3.frac (1049210328009) (1099511627776) := by simp only [q11EdgeS005G011082F04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1049210328009 : Int) * 1099511627776 = (1049210328009 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G011082F04LogArgument / pow2z q11EdgeS005G011082F04LogK)) = q11EdgeS005G011082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G011082F04LogUp_exact : rup (q11EdgeS005G011082F04LogArgument / pow2z q11EdgeS005G011082F04LogK) = q11EdgeS005G011082F04LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 5) = 32 := by decide +kernel
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G011082F04LogK = pow2z (5 : Int) := by simp only [q11EdgeS005G011082F04LogK]
  have hBridge8 : pow2z q11EdgeS005G011082F04LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082F04LogArgument = N3.frac (17354965382828411635464673936901388967217801) (568343690507555038615793327924970025000000) := by simp only [q11EdgeS005G011082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (568343690507555038615793327924970025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (18186998096241761235705386493599040800000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (17354965382828411635464673936901388967217801 : Int) * 1 * (18186998096241761235705386493599040800000000 : Int) = (17354965382828411635464673936901388967217801 : Int) * 568343690507555038615793327924970025000000 * (32 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G011082F04LogArgument / pow2z q11EdgeS005G011082F04LogK) = N3.frac (17354965382828411635464673936901388967217801) (18186998096241761235705386493599040800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (18186998096241761235705386493599040800000000 : Nat) := by decide +kernel
  have hInt17 : ((1049210328010 : Int)-1) * 18186998096241761235705386493599040800000000 < (17354965382828411635464673936901388967217801 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (17354965382828411635464673936901388967217801 : Int) * 1099511627776 ≤ (1049210328010 : Int) * 18186998096241761235705386493599040800000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G011082F04LogArgument / pow2z q11EdgeS005G011082F04LogK)) = N3.frac (1049210328010) 1099511627776 := root129_rup_cert (1049210328010 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G011082F04LogUp = N3.frac (524605164005) (549755813888) := by simp only [q11EdgeS005G011082F04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1049210328010 : Int) * 549755813888 = (524605164005 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G011082F04LogArgument / pow2z q11EdgeS005G011082F04LogK)) = q11EdgeS005G011082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G011082F04LogY_exact : logCoordinate q11EdgeS005G011082F04LogDown = q11EdgeS005G011082F04LogY := by
  have hBridge1 : q11EdgeS005G011082F04LogDown = N3.frac (1049210328009) (1099511627776) := by simp only [q11EdgeS005G011082F04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1049210328009 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-50301299767 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G011082F04LogDown - (1 : Rat)) = N3.frac (-50301299767) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1049210328009 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2148721955785 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G011082F04LogDown + (1 : Rat)) = N3.frac (2148721955785) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2148721955785 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2148721955785 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-50301299767 : Int) * 1099511627776 * (2148721955785 : Int) = (-50301299767 : Int) * 1099511627776 * (2148721955785 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G011082F04LogDown - (1 : Rat)) / (q11EdgeS005G011082F04LogDown + (1 : Rat))) = N3.frac (-50301299767) (2148721955785) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G011082F04LogDown = ((q11EdgeS005G011082F04LogDown - (1 : Rat)) / (q11EdgeS005G011082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G011082F04LogDown = N3.frac (-50301299767) (2148721955785) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G011082F04LogY = N3.frac (-50301299767) (2148721955785) := by simp only [q11EdgeS005G011082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2148721955785 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2148721955785 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-50301299767 : Int) * 2148721955785 = (-50301299767 : Int) * 2148721955785 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G011082F04LogDown = q11EdgeS005G011082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G011082F04LogH0 : Rat := ((1454168734433822079776236826696127815839618526623523195777712387179744995235678225806035412021042484591450694851416096899575612 : Rat) / 1453903056796435729296048948765735314749277732216974477669977342532522904829367896433264838057436925572546152988573208564453125)
def q11EdgeS005G011082F04LogH1 : Rat := ((105001761810754476368773616915670078010351370783028727535870468878633022475610478522555773581511048583 : Rat) / 314901701052553752606818073166864761272645933294896793902759286071229994994807448636355002674958203125)
def q11EdgeS005G011082F04LogH2 : Rat := ((13646290133900692190567973682873872066561528460211200360280074526862478088672 : Rat) / 68204740929763366972768864558386015598817937317862568363234232774570939953125)
def q11EdgeS005G011082F04LogH3 : Rat := ((2111257656313891577780330413288494405192223824684623 : Rat) / 14772504148905145951687758345206881366096526290183125)
def q11EdgeS005G011082F04LogH4 : Rat := ((50809838462821916792917076 : Rat) / 457083598283979034001656275)
def q11EdgeS005G011082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G011082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G011082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G011082F04LogP1 : Rat := ((2530220758249594254289 : Rat) / 4617006043272515494966225)
def q11EdgeS005G011082F04LogP2 : Rat := ((6402017085477151690621413953898081994895521 : Rat) / 21316744803614929223214658506792036603313890750625)
def q11EdgeS005G011082F04LogP3 : Rat := ((16198516524342856222720202353432169530708668075648243068461139569 : Rat) / 98419539581188119729825201382952403461497745047420733568880566774272640625)
def q11EdgeS005G011082F04LogP4 : Rat := ((40985822762741363776217526535288720097074275589297756012099834322764544607499705861441 : Rat) / 454403609022444087455725935305721156237584319328855402457084106884891767669274817657077925937890625)
def q11EdgeS005G011082F04LogP5 : Rat := ((103703179548226933480702404828103229721496565099796366410989949412840847321123582097749855273551208753970449 : Rat) / 2097984208941465698839897472966429025612233379822473993751771057045487597156375030928232089548971032572216670979182119140625)
def q11EdgeS005G011082F04LogP6 : Rat := ((262391937589408566954296394490847337513172586693852504185219346273842667360187423995198612695935382197147033032182165086097505761 : Rat) / 9686405771373054969952032256474309528998661276514321013580062542459900699550991356373678247119207312506595332673788823983828923627309520410400390625)
theorem q11EdgeS005G011082F04LogH6_exact : hsum (q11EdgeS005G011082F04LogY ^ 2) 6 0 = q11EdgeS005G011082F04LogH6 := by
  have hBridge1 : q11EdgeS005G011082F04LogY = N3.frac (-50301299767) (2148721955785) := by simp only [q11EdgeS005G011082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2148721955785 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2148721955785 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4617006043272515494966225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-50301299767 : Int) * (-50301299767 : Int) * (4617006043272515494966225 : Int) = (2530220758249594254289 : Int) * 2148721955785 * 2148721955785 := by decide +kernel
  have hBridge6 : (q11EdgeS005G011082F04LogY * q11EdgeS005G011082F04LogY) = N3.frac (2530220758249594254289) (4617006043272515494966225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082F04LogY ^ 2) = (q11EdgeS005G011082F04LogY * q11EdgeS005G011082F04LogY) := pow_two q11EdgeS005G011082F04LogY
  have hBridge8 : (q11EdgeS005G011082F04LogY ^ 2) = N3.frac (2530220758249594254289) (4617006043272515494966225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082F04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G011082F04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G011082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G011082F04LogH5_exact : hsum (q11EdgeS005G011082F04LogY ^ 2) 5 1 = q11EdgeS005G011082F04LogH5 := by
  have hBridge1 : q11EdgeS005G011082F04LogY = N3.frac (-50301299767) (2148721955785) := by simp only [q11EdgeS005G011082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2148721955785 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2148721955785 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4617006043272515494966225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-50301299767 : Int) * (-50301299767 : Int) * (4617006043272515494966225 : Int) = (2530220758249594254289 : Int) * 2148721955785 * 2148721955785 := by decide +kernel
  have hBridge6 : (q11EdgeS005G011082F04LogY * q11EdgeS005G011082F04LogY) = N3.frac (2530220758249594254289) (4617006043272515494966225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082F04LogY ^ 2) = (q11EdgeS005G011082F04LogY * q11EdgeS005G011082F04LogY) := pow_two q11EdgeS005G011082F04LogY
  have hBridge8 : (q11EdgeS005G011082F04LogY ^ 2) = N3.frac (2530220758249594254289) (4617006043272515494966225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082F04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G011082F04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G011082F04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G011082F04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4617006043272515494966225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (2530220758249594254289 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4617006043272515494966225 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G011082F04LogY ^ 2) * q11EdgeS005G011082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G011082F04LogY ^ 2) * q11EdgeS005G011082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G011082F04LogY ^ 2) * q11EdgeS005G011082F04LogH6)) = q11EdgeS005G011082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G011082F04LogY ^ 2) 5 0 q11EdgeS005G011082F04LogH6 q11EdgeS005G011082F04LogH5 q11EdgeS005G011082F04LogH6_exact hBridge32
theorem q11EdgeS005G011082F04LogH4_exact : hsum (q11EdgeS005G011082F04LogY ^ 2) 4 2 = q11EdgeS005G011082F04LogH4 := by
  have hBridge1 : q11EdgeS005G011082F04LogY = N3.frac (-50301299767) (2148721955785) := by simp only [q11EdgeS005G011082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2148721955785 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2148721955785 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4617006043272515494966225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-50301299767 : Int) * (-50301299767 : Int) * (4617006043272515494966225 : Int) = (2530220758249594254289 : Int) * 2148721955785 * 2148721955785 := by decide +kernel
  have hBridge6 : (q11EdgeS005G011082F04LogY * q11EdgeS005G011082F04LogY) = N3.frac (2530220758249594254289) (4617006043272515494966225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082F04LogY ^ 2) = (q11EdgeS005G011082F04LogY * q11EdgeS005G011082F04LogY) := pow_two q11EdgeS005G011082F04LogY
  have hBridge8 : (q11EdgeS005G011082F04LogY ^ 2) = N3.frac (2530220758249594254289) (4617006043272515494966225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082F04LogH4 = N3.frac (50809838462821916792917076) (457083598283979034001656275) := by simp only [q11EdgeS005G011082F04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G011082F04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G011082F04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4617006043272515494966225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (50787066475997670444628475 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (2530220758249594254289 : Int) * (1 : Int) * (50787066475997670444628475 : Int) = (2530220758249594254289 : Int) * 4617006043272515494966225 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G011082F04LogY ^ 2) * q11EdgeS005G011082F04LogH5) = N3.frac (2530220758249594254289) (50787066475997670444628475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (50787066475997670444628475 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (457083598283979034001656275 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 50787066475997670444628475 + (2530220758249594254289 : Int) * 9) * (457083598283979034001656275 : Int) = (50809838462821916792917076 : Int) * 9 * 50787066475997670444628475 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G011082F04LogY ^ 2) * q11EdgeS005G011082F04LogH5)) = N3.frac (50809838462821916792917076) (457083598283979034001656275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (457083598283979034001656275 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (457083598283979034001656275 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (50809838462821916792917076 : Int) * 457083598283979034001656275 = (50809838462821916792917076 : Int) * 457083598283979034001656275 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G011082F04LogY ^ 2) * q11EdgeS005G011082F04LogH5)) = q11EdgeS005G011082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G011082F04LogY ^ 2) 4 1 q11EdgeS005G011082F04LogH5 q11EdgeS005G011082F04LogH4 q11EdgeS005G011082F04LogH5_exact hBridge32
theorem q11EdgeS005G011082F04LogH3_exact : hsum (q11EdgeS005G011082F04LogY ^ 2) 3 3 = q11EdgeS005G011082F04LogH3 := by
  have hBridge1 : q11EdgeS005G011082F04LogY = N3.frac (-50301299767) (2148721955785) := by simp only [q11EdgeS005G011082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2148721955785 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2148721955785 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4617006043272515494966225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-50301299767 : Int) * (-50301299767 : Int) * (4617006043272515494966225 : Int) = (2530220758249594254289 : Int) * 2148721955785 * 2148721955785 := by decide +kernel
  have hBridge6 : (q11EdgeS005G011082F04LogY * q11EdgeS005G011082F04LogY) = N3.frac (2530220758249594254289) (4617006043272515494966225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082F04LogY ^ 2) = (q11EdgeS005G011082F04LogY * q11EdgeS005G011082F04LogY) := pow_two q11EdgeS005G011082F04LogY
  have hBridge8 : (q11EdgeS005G011082F04LogY ^ 2) = N3.frac (2530220758249594254289) (4617006043272515494966225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082F04LogH3 = N3.frac (2111257656313891577780330413288494405192223824684623) (14772504148905145951687758345206881366096526290183125) := by simp only [q11EdgeS005G011082F04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G011082F04LogH4 = N3.frac (50809838462821916792917076) (457083598283979034001656275) := by simp only [q11EdgeS005G011082F04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4617006043272515494966225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (457083598283979034001656275 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2110357735557877993098251192172411623728075184311875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (2530220758249594254289 : Int) * (50809838462821916792917076 : Int) * (2110357735557877993098251192172411623728075184311875 : Int) = (128560108001940668868460159440397352021234338964 : Int) * 4617006043272515494966225 * 457083598283979034001656275 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G011082F04LogY ^ 2) * q11EdgeS005G011082F04LogH4) = N3.frac (128560108001940668868460159440397352021234338964) (2110357735557877993098251192172411623728075184311875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2110357735557877993098251192172411623728075184311875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (14772504148905145951687758345206881366096526290183125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2110357735557877993098251192172411623728075184311875 + (128560108001940668868460159440397352021234338964 : Int) * 7) * (14772504148905145951687758345206881366096526290183125 : Int) = (2111257656313891577780330413288494405192223824684623 : Int) * 7 * 2110357735557877993098251192172411623728075184311875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G011082F04LogY ^ 2) * q11EdgeS005G011082F04LogH4)) = N3.frac (2111257656313891577780330413288494405192223824684623) (14772504148905145951687758345206881366096526290183125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14772504148905145951687758345206881366096526290183125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (14772504148905145951687758345206881366096526290183125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2111257656313891577780330413288494405192223824684623 : Int) * 14772504148905145951687758345206881366096526290183125 = (2111257656313891577780330413288494405192223824684623 : Int) * 14772504148905145951687758345206881366096526290183125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G011082F04LogY ^ 2) * q11EdgeS005G011082F04LogH4)) = q11EdgeS005G011082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G011082F04LogY ^ 2) 3 2 q11EdgeS005G011082F04LogH4 q11EdgeS005G011082F04LogH3 q11EdgeS005G011082F04LogH4_exact hBridge32
theorem q11EdgeS005G011082F04LogH2_exact : hsum (q11EdgeS005G011082F04LogY ^ 2) 2 4 = q11EdgeS005G011082F04LogH2 := by
  have hBridge1 : q11EdgeS005G011082F04LogY = N3.frac (-50301299767) (2148721955785) := by simp only [q11EdgeS005G011082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2148721955785 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2148721955785 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4617006043272515494966225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-50301299767 : Int) * (-50301299767 : Int) * (4617006043272515494966225 : Int) = (2530220758249594254289 : Int) * 2148721955785 * 2148721955785 := by decide +kernel
  have hBridge6 : (q11EdgeS005G011082F04LogY * q11EdgeS005G011082F04LogY) = N3.frac (2530220758249594254289) (4617006043272515494966225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082F04LogY ^ 2) = (q11EdgeS005G011082F04LogY * q11EdgeS005G011082F04LogY) := pow_two q11EdgeS005G011082F04LogY
  have hBridge8 : (q11EdgeS005G011082F04LogY ^ 2) = N3.frac (2530220758249594254289) (4617006043272515494966225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082F04LogH2 = N3.frac (13646290133900692190567973682873872066561528460211200360280074526862478088672) (68204740929763366972768864558386015598817937317862568363234232774570939953125) := by simp only [q11EdgeS005G011082F04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G011082F04LogH3 = N3.frac (2111257656313891577780330413288494405192223824684623) (14772504148905145951687758345206881366096526290183125) := by simp only [q11EdgeS005G011082F04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4617006043272515494966225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (14772504148905145951687758345206881366096526290183125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (68204740929763366972768864558386015598817937317862568363234232774570939953125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (2530220758249594254289 : Int) * (2111257656313891577780330413288494405192223824684623 : Int) * (68204740929763366972768864558386015598817937317862568363234232774570939953125 : Int) = (5341947948018796014200771196668946797940996638686687633227971948290098047 : Int) * 4617006043272515494966225 * 14772504148905145951687758345206881366096526290183125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G011082F04LogY ^ 2) * q11EdgeS005G011082F04LogH3) = N3.frac (5341947948018796014200771196668946797940996638686687633227971948290098047) (68204740929763366972768864558386015598817937317862568363234232774570939953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (68204740929763366972768864558386015598817937317862568363234232774570939953125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (68204740929763366972768864558386015598817937317862568363234232774570939953125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 68204740929763366972768864558386015598817937317862568363234232774570939953125 + (5341947948018796014200771196668946797940996638686687633227971948290098047 : Int) * 5) * (68204740929763366972768864558386015598817937317862568363234232774570939953125 : Int) = (13646290133900692190567973682873872066561528460211200360280074526862478088672 : Int) * 5 * 68204740929763366972768864558386015598817937317862568363234232774570939953125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G011082F04LogY ^ 2) * q11EdgeS005G011082F04LogH3)) = N3.frac (13646290133900692190567973682873872066561528460211200360280074526862478088672) (68204740929763366972768864558386015598817937317862568363234232774570939953125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (68204740929763366972768864558386015598817937317862568363234232774570939953125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (68204740929763366972768864558386015598817937317862568363234232774570939953125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (13646290133900692190567973682873872066561528460211200360280074526862478088672 : Int) * 68204740929763366972768864558386015598817937317862568363234232774570939953125 = (13646290133900692190567973682873872066561528460211200360280074526862478088672 : Int) * 68204740929763366972768864558386015598817937317862568363234232774570939953125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G011082F04LogY ^ 2) * q11EdgeS005G011082F04LogH3)) = q11EdgeS005G011082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G011082F04LogY ^ 2) 2 3 q11EdgeS005G011082F04LogH3 q11EdgeS005G011082F04LogH2 q11EdgeS005G011082F04LogH3_exact hBridge32
theorem q11EdgeS005G011082F04LogH1_exact : hsum (q11EdgeS005G011082F04LogY ^ 2) 1 5 = q11EdgeS005G011082F04LogH1 := by
  have hBridge1 : q11EdgeS005G011082F04LogY = N3.frac (-50301299767) (2148721955785) := by simp only [q11EdgeS005G011082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2148721955785 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2148721955785 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4617006043272515494966225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-50301299767 : Int) * (-50301299767 : Int) * (4617006043272515494966225 : Int) = (2530220758249594254289 : Int) * 2148721955785 * 2148721955785 := by decide +kernel
  have hBridge6 : (q11EdgeS005G011082F04LogY * q11EdgeS005G011082F04LogY) = N3.frac (2530220758249594254289) (4617006043272515494966225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082F04LogY ^ 2) = (q11EdgeS005G011082F04LogY * q11EdgeS005G011082F04LogY) := pow_two q11EdgeS005G011082F04LogY
  have hBridge8 : (q11EdgeS005G011082F04LogY ^ 2) = N3.frac (2530220758249594254289) (4617006043272515494966225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082F04LogH1 = N3.frac (105001761810754476368773616915670078010351370783028727535870468878633022475610478522555773581511048583) (314901701052553752606818073166864761272645933294896793902759286071229994994807448636355002674958203125) := by simp only [q11EdgeS005G011082F04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G011082F04LogH2 = N3.frac (13646290133900692190567973682873872066561528460211200360280074526862478088672) (68204740929763366972768864558386015598817937317862568363234232774570939953125) := by simp only [q11EdgeS005G011082F04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4617006043272515494966225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (68204740929763366972768864558386015598817937317862568363234232774570939953125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (314901701052553752606818073166864761272645933294896793902759286071229994994807448636355002674958203125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (2530220758249594254289 : Int) * (13646290133900692190567973682873872066561528460211200360280074526862478088672 : Int) * (314901701052553752606818073166864761272645933294896793902759286071229994994807448636355002674958203125 : Int) = (34528126569892166500925860048490919469393018063129568284040188223024144007995643770772689858314208 : Int) * 4617006043272515494966225 * 68204740929763366972768864558386015598817937317862568363234232774570939953125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G011082F04LogY ^ 2) * q11EdgeS005G011082F04LogH2) = N3.frac (34528126569892166500925860048490919469393018063129568284040188223024144007995643770772689858314208) (314901701052553752606818073166864761272645933294896793902759286071229994994807448636355002674958203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (314901701052553752606818073166864761272645933294896793902759286071229994994807448636355002674958203125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (314901701052553752606818073166864761272645933294896793902759286071229994994807448636355002674958203125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 314901701052553752606818073166864761272645933294896793902759286071229994994807448636355002674958203125 + (34528126569892166500925860048490919469393018063129568284040188223024144007995643770772689858314208 : Int) * 3) * (314901701052553752606818073166864761272645933294896793902759286071229994994807448636355002674958203125 : Int) = (105001761810754476368773616915670078010351370783028727535870468878633022475610478522555773581511048583 : Int) * 3 * 314901701052553752606818073166864761272645933294896793902759286071229994994807448636355002674958203125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G011082F04LogY ^ 2) * q11EdgeS005G011082F04LogH2)) = N3.frac (105001761810754476368773616915670078010351370783028727535870468878633022475610478522555773581511048583) (314901701052553752606818073166864761272645933294896793902759286071229994994807448636355002674958203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (314901701052553752606818073166864761272645933294896793902759286071229994994807448636355002674958203125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (314901701052553752606818073166864761272645933294896793902759286071229994994807448636355002674958203125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (105001761810754476368773616915670078010351370783028727535870468878633022475610478522555773581511048583 : Int) * 314901701052553752606818073166864761272645933294896793902759286071229994994807448636355002674958203125 = (105001761810754476368773616915670078010351370783028727535870468878633022475610478522555773581511048583 : Int) * 314901701052553752606818073166864761272645933294896793902759286071229994994807448636355002674958203125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G011082F04LogY ^ 2) * q11EdgeS005G011082F04LogH2)) = q11EdgeS005G011082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G011082F04LogY ^ 2) 1 4 q11EdgeS005G011082F04LogH2 q11EdgeS005G011082F04LogH1 q11EdgeS005G011082F04LogH2_exact hBridge32
theorem q11EdgeS005G011082F04LogH0_exact : hsum (q11EdgeS005G011082F04LogY ^ 2) 0 6 = q11EdgeS005G011082F04LogH0 := by
  have hBridge1 : q11EdgeS005G011082F04LogY = N3.frac (-50301299767) (2148721955785) := by simp only [q11EdgeS005G011082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2148721955785 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2148721955785 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4617006043272515494966225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-50301299767 : Int) * (-50301299767 : Int) * (4617006043272515494966225 : Int) = (2530220758249594254289 : Int) * 2148721955785 * 2148721955785 := by decide +kernel
  have hBridge6 : (q11EdgeS005G011082F04LogY * q11EdgeS005G011082F04LogY) = N3.frac (2530220758249594254289) (4617006043272515494966225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082F04LogY ^ 2) = (q11EdgeS005G011082F04LogY * q11EdgeS005G011082F04LogY) := pow_two q11EdgeS005G011082F04LogY
  have hBridge8 : (q11EdgeS005G011082F04LogY ^ 2) = N3.frac (2530220758249594254289) (4617006043272515494966225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082F04LogH0 = N3.frac (1454168734433822079776236826696127815839618526623523195777712387179744995235678225806035412021042484591450694851416096899575612) (1453903056796435729296048948765735314749277732216974477669977342532522904829367896433264838057436925572546152988573208564453125) := by simp only [q11EdgeS005G011082F04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G011082F04LogH1 = N3.frac (105001761810754476368773616915670078010351370783028727535870468878633022475610478522555773581511048583) (314901701052553752606818073166864761272645933294896793902759286071229994994807448636355002674958203125) := by simp only [q11EdgeS005G011082F04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4617006043272515494966225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (314901701052553752606818073166864761272645933294896793902759286071229994994807448636355002674958203125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1453903056796435729296048948765735314749277732216974477669977342532522904829367896433264838057436925572546152988573208564453125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (2530220758249594254289 : Int) * (105001761810754476368773616915670078010351370783028727535870468878633022475610478522555773581511048583 : Int) * (1453903056796435729296048948765735314749277732216974477669977342532522904829367896433264838057436925572546152988573208564453125 : Int) = (265677637386350480187877930392501090340794406548718107735044647222090406310329372770573963605559018904541862842888335122487 : Int) * 4617006043272515494966225 * 314901701052553752606818073166864761272645933294896793902759286071229994994807448636355002674958203125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G011082F04LogY ^ 2) * q11EdgeS005G011082F04LogH1) = N3.frac (265677637386350480187877930392501090340794406548718107735044647222090406310329372770573963605559018904541862842888335122487) (1453903056796435729296048948765735314749277732216974477669977342532522904829367896433264838057436925572546152988573208564453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1453903056796435729296048948765735314749277732216974477669977342532522904829367896433264838057436925572546152988573208564453125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1453903056796435729296048948765735314749277732216974477669977342532522904829367896433264838057436925572546152988573208564453125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1453903056796435729296048948765735314749277732216974477669977342532522904829367896433264838057436925572546152988573208564453125 + (265677637386350480187877930392501090340794406548718107735044647222090406310329372770573963605559018904541862842888335122487 : Int) * 1) * (1453903056796435729296048948765735314749277732216974477669977342532522904829367896433264838057436925572546152988573208564453125 : Int) = (1454168734433822079776236826696127815839618526623523195777712387179744995235678225806035412021042484591450694851416096899575612 : Int) * 1 * 1453903056796435729296048948765735314749277732216974477669977342532522904829367896433264838057436925572546152988573208564453125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G011082F04LogY ^ 2) * q11EdgeS005G011082F04LogH1)) = N3.frac (1454168734433822079776236826696127815839618526623523195777712387179744995235678225806035412021042484591450694851416096899575612) (1453903056796435729296048948765735314749277732216974477669977342532522904829367896433264838057436925572546152988573208564453125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1453903056796435729296048948765735314749277732216974477669977342532522904829367896433264838057436925572546152988573208564453125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1453903056796435729296048948765735314749277732216974477669977342532522904829367896433264838057436925572546152988573208564453125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1454168734433822079776236826696127815839618526623523195777712387179744995235678225806035412021042484591450694851416096899575612 : Int) * 1453903056796435729296048948765735314749277732216974477669977342532522904829367896433264838057436925572546152988573208564453125 = (1454168734433822079776236826696127815839618526623523195777712387179744995235678225806035412021042484591450694851416096899575612 : Int) * 1453903056796435729296048948765735314749277732216974477669977342532522904829367896433264838057436925572546152988573208564453125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G011082F04LogY ^ 2) * q11EdgeS005G011082F04LogH1)) = q11EdgeS005G011082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G011082F04LogY ^ 2) 0 5 q11EdgeS005G011082F04LogH1 q11EdgeS005G011082F04LogH0 q11EdgeS005G011082F04LogH1_exact hBridge32
theorem q11EdgeS005G011082F04LogP0_exact : (q11EdgeS005G011082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G011082F04LogP0 := by
  have hBridge1 : q11EdgeS005G011082F04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G011082F04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G011082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G011082F04LogP1_exact : (q11EdgeS005G011082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G011082F04LogP1 := by
  have hBridge1 : q11EdgeS005G011082F04LogP1 = N3.frac (2530220758249594254289) (4617006043272515494966225) := by simp only [q11EdgeS005G011082F04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G011082F04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G011082F04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G011082F04LogY = N3.frac (-50301299767) (2148721955785) := by simp only [q11EdgeS005G011082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2148721955785 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2148721955785 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4617006043272515494966225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-50301299767 : Int) * (-50301299767 : Int) * (4617006043272515494966225 : Int) = (2530220758249594254289 : Int) * 2148721955785 * 2148721955785 := by decide +kernel
  have hBridge8 : (q11EdgeS005G011082F04LogY * q11EdgeS005G011082F04LogY) = N3.frac (2530220758249594254289) (4617006043272515494966225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082F04LogY ^ 2) = (q11EdgeS005G011082F04LogY * q11EdgeS005G011082F04LogY) := pow_two q11EdgeS005G011082F04LogY
  have hBridge10 : (q11EdgeS005G011082F04LogY ^ 2) = N3.frac (2530220758249594254289) (4617006043272515494966225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4617006043272515494966225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4617006043272515494966225 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (2530220758249594254289 : Int) * (4617006043272515494966225 : Int) = (2530220758249594254289 : Int) * 1 * 4617006043272515494966225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G011082F04LogP0 * (q11EdgeS005G011082F04LogY ^ 2)) = N3.frac (2530220758249594254289) (4617006043272515494966225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4617006043272515494966225 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4617006043272515494966225 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2530220758249594254289 : Int) * 4617006043272515494966225 = (2530220758249594254289 : Int) * 4617006043272515494966225 := by decide +kernel
  have hBridge19 : (q11EdgeS005G011082F04LogP0 * (q11EdgeS005G011082F04LogY ^ 2)) = q11EdgeS005G011082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082F04LogY ^ 2) 0 q11EdgeS005G011082F04LogP0 q11EdgeS005G011082F04LogP1 q11EdgeS005G011082F04LogP0_exact hBridge19
theorem q11EdgeS005G011082F04LogP2_exact : (q11EdgeS005G011082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G011082F04LogP2 := by
  have hBridge1 : q11EdgeS005G011082F04LogP2 = N3.frac (6402017085477151690621413953898081994895521) (21316744803614929223214658506792036603313890750625) := by simp only [q11EdgeS005G011082F04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G011082F04LogP1 = N3.frac (2530220758249594254289) (4617006043272515494966225) := by simp only [q11EdgeS005G011082F04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G011082F04LogY = N3.frac (-50301299767) (2148721955785) := by simp only [q11EdgeS005G011082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2148721955785 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2148721955785 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4617006043272515494966225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-50301299767 : Int) * (-50301299767 : Int) * (4617006043272515494966225 : Int) = (2530220758249594254289 : Int) * 2148721955785 * 2148721955785 := by decide +kernel
  have hBridge8 : (q11EdgeS005G011082F04LogY * q11EdgeS005G011082F04LogY) = N3.frac (2530220758249594254289) (4617006043272515494966225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082F04LogY ^ 2) = (q11EdgeS005G011082F04LogY * q11EdgeS005G011082F04LogY) := pow_two q11EdgeS005G011082F04LogY
  have hBridge10 : (q11EdgeS005G011082F04LogY ^ 2) = N3.frac (2530220758249594254289) (4617006043272515494966225) := hBridge9.trans hBridge8
  have hInt11 : (4617006043272515494966225 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4617006043272515494966225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (21316744803614929223214658506792036603313890750625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2530220758249594254289 : Int) * (2530220758249594254289 : Int) * (21316744803614929223214658506792036603313890750625 : Int) = (6402017085477151690621413953898081994895521 : Int) * 4617006043272515494966225 * 4617006043272515494966225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G011082F04LogP1 * (q11EdgeS005G011082F04LogY ^ 2)) = N3.frac (6402017085477151690621413953898081994895521) (21316744803614929223214658506792036603313890750625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21316744803614929223214658506792036603313890750625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (21316744803614929223214658506792036603313890750625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (6402017085477151690621413953898081994895521 : Int) * 21316744803614929223214658506792036603313890750625 = (6402017085477151690621413953898081994895521 : Int) * 21316744803614929223214658506792036603313890750625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G011082F04LogP1 * (q11EdgeS005G011082F04LogY ^ 2)) = q11EdgeS005G011082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082F04LogY ^ 2) 1 q11EdgeS005G011082F04LogP1 q11EdgeS005G011082F04LogP2 q11EdgeS005G011082F04LogP1_exact hBridge19
theorem q11EdgeS005G011082F04LogP3_exact : (q11EdgeS005G011082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G011082F04LogP3 := by
  have hBridge1 : q11EdgeS005G011082F04LogP3 = N3.frac (16198516524342856222720202353432169530708668075648243068461139569) (98419539581188119729825201382952403461497745047420733568880566774272640625) := by simp only [q11EdgeS005G011082F04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G011082F04LogP2 = N3.frac (6402017085477151690621413953898081994895521) (21316744803614929223214658506792036603313890750625) := by simp only [q11EdgeS005G011082F04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G011082F04LogY = N3.frac (-50301299767) (2148721955785) := by simp only [q11EdgeS005G011082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2148721955785 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2148721955785 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4617006043272515494966225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-50301299767 : Int) * (-50301299767 : Int) * (4617006043272515494966225 : Int) = (2530220758249594254289 : Int) * 2148721955785 * 2148721955785 := by decide +kernel
  have hBridge8 : (q11EdgeS005G011082F04LogY * q11EdgeS005G011082F04LogY) = N3.frac (2530220758249594254289) (4617006043272515494966225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082F04LogY ^ 2) = (q11EdgeS005G011082F04LogY * q11EdgeS005G011082F04LogY) := pow_two q11EdgeS005G011082F04LogY
  have hBridge10 : (q11EdgeS005G011082F04LogY ^ 2) = N3.frac (2530220758249594254289) (4617006043272515494966225) := hBridge9.trans hBridge8
  have hInt11 : (21316744803614929223214658506792036603313890750625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4617006043272515494966225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (98419539581188119729825201382952403461497745047420733568880566774272640625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (6402017085477151690621413953898081994895521 : Int) * (2530220758249594254289 : Int) * (98419539581188119729825201382952403461497745047420733568880566774272640625 : Int) = (16198516524342856222720202353432169530708668075648243068461139569 : Int) * 21316744803614929223214658506792036603313890750625 * 4617006043272515494966225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G011082F04LogP2 * (q11EdgeS005G011082F04LogY ^ 2)) = N3.frac (16198516524342856222720202353432169530708668075648243068461139569) (98419539581188119729825201382952403461497745047420733568880566774272640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (98419539581188119729825201382952403461497745047420733568880566774272640625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (98419539581188119729825201382952403461497745047420733568880566774272640625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (16198516524342856222720202353432169530708668075648243068461139569 : Int) * 98419539581188119729825201382952403461497745047420733568880566774272640625 = (16198516524342856222720202353432169530708668075648243068461139569 : Int) * 98419539581188119729825201382952403461497745047420733568880566774272640625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G011082F04LogP2 * (q11EdgeS005G011082F04LogY ^ 2)) = q11EdgeS005G011082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082F04LogY ^ 2) 2 q11EdgeS005G011082F04LogP2 q11EdgeS005G011082F04LogP3 q11EdgeS005G011082F04LogP2_exact hBridge19
theorem q11EdgeS005G011082F04LogP4_exact : (q11EdgeS005G011082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G011082F04LogP4 := by
  have hBridge1 : q11EdgeS005G011082F04LogP4 = N3.frac (40985822762741363776217526535288720097074275589297756012099834322764544607499705861441) (454403609022444087455725935305721156237584319328855402457084106884891767669274817657077925937890625) := by simp only [q11EdgeS005G011082F04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G011082F04LogP3 = N3.frac (16198516524342856222720202353432169530708668075648243068461139569) (98419539581188119729825201382952403461497745047420733568880566774272640625) := by simp only [q11EdgeS005G011082F04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G011082F04LogY = N3.frac (-50301299767) (2148721955785) := by simp only [q11EdgeS005G011082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2148721955785 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2148721955785 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4617006043272515494966225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-50301299767 : Int) * (-50301299767 : Int) * (4617006043272515494966225 : Int) = (2530220758249594254289 : Int) * 2148721955785 * 2148721955785 := by decide +kernel
  have hBridge8 : (q11EdgeS005G011082F04LogY * q11EdgeS005G011082F04LogY) = N3.frac (2530220758249594254289) (4617006043272515494966225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082F04LogY ^ 2) = (q11EdgeS005G011082F04LogY * q11EdgeS005G011082F04LogY) := pow_two q11EdgeS005G011082F04LogY
  have hBridge10 : (q11EdgeS005G011082F04LogY ^ 2) = N3.frac (2530220758249594254289) (4617006043272515494966225) := hBridge9.trans hBridge8
  have hInt11 : (98419539581188119729825201382952403461497745047420733568880566774272640625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4617006043272515494966225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (454403609022444087455725935305721156237584319328855402457084106884891767669274817657077925937890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (16198516524342856222720202353432169530708668075648243068461139569 : Int) * (2530220758249594254289 : Int) * (454403609022444087455725935305721156237584319328855402457084106884891767669274817657077925937890625 : Int) = (40985822762741363776217526535288720097074275589297756012099834322764544607499705861441 : Int) * 98419539581188119729825201382952403461497745047420733568880566774272640625 * 4617006043272515494966225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G011082F04LogP3 * (q11EdgeS005G011082F04LogY ^ 2)) = N3.frac (40985822762741363776217526535288720097074275589297756012099834322764544607499705861441) (454403609022444087455725935305721156237584319328855402457084106884891767669274817657077925937890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (454403609022444087455725935305721156237584319328855402457084106884891767669274817657077925937890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (454403609022444087455725935305721156237584319328855402457084106884891767669274817657077925937890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (40985822762741363776217526535288720097074275589297756012099834322764544607499705861441 : Int) * 454403609022444087455725935305721156237584319328855402457084106884891767669274817657077925937890625 = (40985822762741363776217526535288720097074275589297756012099834322764544607499705861441 : Int) * 454403609022444087455725935305721156237584319328855402457084106884891767669274817657077925937890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G011082F04LogP3 * (q11EdgeS005G011082F04LogY ^ 2)) = q11EdgeS005G011082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082F04LogY ^ 2) 3 q11EdgeS005G011082F04LogP3 q11EdgeS005G011082F04LogP4 q11EdgeS005G011082F04LogP3_exact hBridge19
theorem q11EdgeS005G011082F04LogP5_exact : (q11EdgeS005G011082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G011082F04LogP5 := by
  have hBridge1 : q11EdgeS005G011082F04LogP5 = N3.frac (103703179548226933480702404828103229721496565099796366410989949412840847321123582097749855273551208753970449) (2097984208941465698839897472966429025612233379822473993751771057045487597156375030928232089548971032572216670979182119140625) := by simp only [q11EdgeS005G011082F04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G011082F04LogP4 = N3.frac (40985822762741363776217526535288720097074275589297756012099834322764544607499705861441) (454403609022444087455725935305721156237584319328855402457084106884891767669274817657077925937890625) := by simp only [q11EdgeS005G011082F04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G011082F04LogY = N3.frac (-50301299767) (2148721955785) := by simp only [q11EdgeS005G011082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2148721955785 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2148721955785 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4617006043272515494966225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-50301299767 : Int) * (-50301299767 : Int) * (4617006043272515494966225 : Int) = (2530220758249594254289 : Int) * 2148721955785 * 2148721955785 := by decide +kernel
  have hBridge8 : (q11EdgeS005G011082F04LogY * q11EdgeS005G011082F04LogY) = N3.frac (2530220758249594254289) (4617006043272515494966225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082F04LogY ^ 2) = (q11EdgeS005G011082F04LogY * q11EdgeS005G011082F04LogY) := pow_two q11EdgeS005G011082F04LogY
  have hBridge10 : (q11EdgeS005G011082F04LogY ^ 2) = N3.frac (2530220758249594254289) (4617006043272515494966225) := hBridge9.trans hBridge8
  have hInt11 : (454403609022444087455725935305721156237584319328855402457084106884891767669274817657077925937890625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4617006043272515494966225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2097984208941465698839897472966429025612233379822473993751771057045487597156375030928232089548971032572216670979182119140625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (40985822762741363776217526535288720097074275589297756012099834322764544607499705861441 : Int) * (2530220758249594254289 : Int) * (2097984208941465698839897472966429025612233379822473993751771057045487597156375030928232089548971032572216670979182119140625 : Int) = (103703179548226933480702404828103229721496565099796366410989949412840847321123582097749855273551208753970449 : Int) * 454403609022444087455725935305721156237584319328855402457084106884891767669274817657077925937890625 * 4617006043272515494966225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G011082F04LogP4 * (q11EdgeS005G011082F04LogY ^ 2)) = N3.frac (103703179548226933480702404828103229721496565099796366410989949412840847321123582097749855273551208753970449) (2097984208941465698839897472966429025612233379822473993751771057045487597156375030928232089548971032572216670979182119140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2097984208941465698839897472966429025612233379822473993751771057045487597156375030928232089548971032572216670979182119140625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2097984208941465698839897472966429025612233379822473993751771057045487597156375030928232089548971032572216670979182119140625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (103703179548226933480702404828103229721496565099796366410989949412840847321123582097749855273551208753970449 : Int) * 2097984208941465698839897472966429025612233379822473993751771057045487597156375030928232089548971032572216670979182119140625 = (103703179548226933480702404828103229721496565099796366410989949412840847321123582097749855273551208753970449 : Int) * 2097984208941465698839897472966429025612233379822473993751771057045487597156375030928232089548971032572216670979182119140625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G011082F04LogP4 * (q11EdgeS005G011082F04LogY ^ 2)) = q11EdgeS005G011082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082F04LogY ^ 2) 4 q11EdgeS005G011082F04LogP4 q11EdgeS005G011082F04LogP5 q11EdgeS005G011082F04LogP4_exact hBridge19
theorem q11EdgeS005G011082F04LogP6_exact : (q11EdgeS005G011082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G011082F04LogP6 := by
  have hBridge1 : q11EdgeS005G011082F04LogP6 = N3.frac (262391937589408566954296394490847337513172586693852504185219346273842667360187423995198612695935382197147033032182165086097505761) (9686405771373054969952032256474309528998661276514321013580062542459900699550991356373678247119207312506595332673788823983828923627309520410400390625) := by simp only [q11EdgeS005G011082F04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G011082F04LogP5 = N3.frac (103703179548226933480702404828103229721496565099796366410989949412840847321123582097749855273551208753970449) (2097984208941465698839897472966429025612233379822473993751771057045487597156375030928232089548971032572216670979182119140625) := by simp only [q11EdgeS005G011082F04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G011082F04LogY = N3.frac (-50301299767) (2148721955785) := by simp only [q11EdgeS005G011082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2148721955785 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2148721955785 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4617006043272515494966225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-50301299767 : Int) * (-50301299767 : Int) * (4617006043272515494966225 : Int) = (2530220758249594254289 : Int) * 2148721955785 * 2148721955785 := by decide +kernel
  have hBridge8 : (q11EdgeS005G011082F04LogY * q11EdgeS005G011082F04LogY) = N3.frac (2530220758249594254289) (4617006043272515494966225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082F04LogY ^ 2) = (q11EdgeS005G011082F04LogY * q11EdgeS005G011082F04LogY) := pow_two q11EdgeS005G011082F04LogY
  have hBridge10 : (q11EdgeS005G011082F04LogY ^ 2) = N3.frac (2530220758249594254289) (4617006043272515494966225) := hBridge9.trans hBridge8
  have hInt11 : (2097984208941465698839897472966429025612233379822473993751771057045487597156375030928232089548971032572216670979182119140625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4617006043272515494966225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (9686405771373054969952032256474309528998661276514321013580062542459900699550991356373678247119207312506595332673788823983828923627309520410400390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (103703179548226933480702404828103229721496565099796366410989949412840847321123582097749855273551208753970449 : Int) * (2530220758249594254289 : Int) * (9686405771373054969952032256474309528998661276514321013580062542459900699550991356373678247119207312506595332673788823983828923627309520410400390625 : Int) = (262391937589408566954296394490847337513172586693852504185219346273842667360187423995198612695935382197147033032182165086097505761 : Int) * 2097984208941465698839897472966429025612233379822473993751771057045487597156375030928232089548971032572216670979182119140625 * 4617006043272515494966225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G011082F04LogP5 * (q11EdgeS005G011082F04LogY ^ 2)) = N3.frac (262391937589408566954296394490847337513172586693852504185219346273842667360187423995198612695935382197147033032182165086097505761) (9686405771373054969952032256474309528998661276514321013580062542459900699550991356373678247119207312506595332673788823983828923627309520410400390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9686405771373054969952032256474309528998661276514321013580062542459900699550991356373678247119207312506595332673788823983828923627309520410400390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (9686405771373054969952032256474309528998661276514321013580062542459900699550991356373678247119207312506595332673788823983828923627309520410400390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (262391937589408566954296394490847337513172586693852504185219346273842667360187423995198612695935382197147033032182165086097505761 : Int) * 9686405771373054969952032256474309528998661276514321013580062542459900699550991356373678247119207312506595332673788823983828923627309520410400390625 = (262391937589408566954296394490847337513172586693852504185219346273842667360187423995198612695935382197147033032182165086097505761 : Int) * 9686405771373054969952032256474309528998661276514321013580062542459900699550991356373678247119207312506595332673788823983828923627309520410400390625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G011082F04LogP5 * (q11EdgeS005G011082F04LogY ^ 2)) = q11EdgeS005G011082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082F04LogY ^ 2) 5 q11EdgeS005G011082F04LogP5 q11EdgeS005G011082F04LogP6 q11EdgeS005G011082F04LogP5_exact hBridge19
def q11EdgeS005G011082F04LogPositive : QI := ⟨((1879564335189 : Rat) / 549755813888), ((939782167595 : Rat) / 274877906944)⟩
theorem q11EdgeS005G011082F04LogPositive_exact : logPos q11EdgeS005G011082F04LogArgument q11EdgeS005G011082F04LogK = q11EdgeS005G011082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G011082F04LogArgument q11EdgeS005G011082F04LogK q11EdgeS005G011082F04LogDown q11EdgeS005G011082F04LogUp q11EdgeS005G011082F04LogY q11EdgeS005G011082F04LogH0 q11EdgeS005G011082F04LogP6 q11EdgeS005G011082F04LogPositive
    q11EdgeS005G011082F04LogDown_exact q11EdgeS005G011082F04LogUp_exact q11EdgeS005G011082F04LogY_exact q11EdgeS005G011082F04LogH0_exact q11EdgeS005G011082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G011082F04LogDown = N3.frac (1049210328009) (1099511627776) := by simp only [q11EdgeS005G011082F04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G011082F04LogUp = N3.frac (524605164005) (549755813888) := by simp only [q11EdgeS005G011082F04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G011082F04LogY = N3.frac (-50301299767) (2148721955785) := by simp only [q11EdgeS005G011082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G011082F04LogH0 = N3.frac (1454168734433822079776236826696127815839618526623523195777712387179744995235678225806035412021042484591450694851416096899575612) (1453903056796435729296048948765735314749277732216974477669977342532522904829367896433264838057436925572546152988573208564453125) := by simp only [q11EdgeS005G011082F04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G011082F04LogP6 = N3.frac (262391937589408566954296394490847337513172586693852504185219346273842667360187423995198612695935382197147033032182165086097505761) (9686405771373054969952032256474309528998661276514321013580062542459900699550991356373678247119207312506595332673788823983828923627309520410400390625) := by simp only [q11EdgeS005G011082F04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1049210328009 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G011082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2148721955785 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-50301299767 : Int) * 1 < (0 : Int) * 2148721955785 := by decide +kernel
  have hBridge16 : q11EdgeS005G011082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G011082F04LogY) = N3.frac (50301299767) (2148721955785) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-50301299767) (2148721955785))
  have hInt18 : (2148721955785 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1453903056796435729296048948765735314749277732216974477669977342532522904829367896433264838057436925572546152988573208564453125 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3124033419721427316870059118465004047301710605685406903634462525223119481035268808129376148563647170880518850751784847463264430978955078125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-50301299767 : Int) * (1454168734433822079776236826696127815839618526623523195777712387179744995235678225806035412021042484591450694851416096899575612 : Int) * (3124033419721427316870059118465004047301710605685406903634462525223119481035268808129376148563647170880518850751784847463264430978955078125 : Int) = (-73146577422554699458367876902826753482695622302616710624492539485037520715967837249824102457887813329277039927121524614594672154294482404 : Int) * 2148721955785 * 1453903056796435729296048948765735314749277732216974477669977342532522904829367896433264838057436925572546152988573208564453125 := by decide +kernel
  have hBridge22 : (q11EdgeS005G011082F04LogY * q11EdgeS005G011082F04LogH0) = N3.frac (-73146577422554699458367876902826753482695622302616710624492539485037520715967837249824102457887813329277039927121524614594672154294482404) (3124033419721427316870059118465004047301710605685406903634462525223119481035268808129376148563647170880518850751784847463264430978955078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (3124033419721427316870059118465004047301710605685406903634462525223119481035268808129376148563647170880518850751784847463264430978955078125 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3124033419721427316870059118465004047301710605685406903634462525223119481035268808129376148563647170880518850751784847463264430978955078125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-73146577422554699458367876902826753482695622302616710624492539485037520715967837249824102457887813329277039927121524614594672154294482404 : Int) * (3124033419721427316870059118465004047301710605685406903634462525223119481035268808129376148563647170880518850751784847463264430978955078125 : Int) = (-146293154845109398916735753805653506965391244605233421248985078970075041431935674499648204915775626658554079854243049229189344308588964808 : Int) * 1 * 3124033419721427316870059118465004047301710605685406903634462525223119481035268808129376148563647170880518850751784847463264430978955078125 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G011082F04LogY * q11EdgeS005G011082F04LogH0)) = N3.frac (-146293154845109398916735753805653506965391244605233421248985078970075041431935674499648204915775626658554079854243049229189344308588964808) (3124033419721427316870059118465004047301710605685406903634462525223119481035268808129376148563647170880518850751784847463264430978955078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2148721955785 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (9686405771373054969952032256474309528998661276514321013580062542459900699550991356373678247119207312506595332673788823983828923627309520410400390625 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (20813392753591822239885645157766885099757465630718596535861075530917057436076095818602879848444293678568045213934376235276607999989323909133785903198677978515625 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (50301299767 : Int) * (262391937589408566954296394490847337513172586693852504185219346273842667360187423995198612695935382197147033032182165086097505761 : Int) * (20813392753591822239885645157766885099757465630718596535861075530917057436076095818602879848444293678568045213934376235276607999989323909133785903198677978515625 : Int) = (13198655509128795690605953127851399262083918594494270269104340427568334481879654175686014185920777682360408000726446044146872001475070457687 : Int) * 2148721955785 * 9686405771373054969952032256474309528998661276514321013580062542459900699550991356373678247119207312506595332673788823983828923627309520410400390625 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G011082F04LogY) * q11EdgeS005G011082F04LogP6) = N3.frac (13198655509128795690605953127851399262083918594494270269104340427568334481879654175686014185920777682360408000726446044146872001475070457687) (20813392753591822239885645157766885099757465630718596535861075530917057436076095818602879848444293678568045213934376235276607999989323909133785903198677978515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2148721955785 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (2148721955785 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (4617006043272515494966225 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-50301299767 : Int) * (-50301299767 : Int) * (4617006043272515494966225 : Int) = (2530220758249594254289 : Int) * 2148721955785 * 2148721955785 := by decide +kernel
  have hBridge37 : (q11EdgeS005G011082F04LogY * q11EdgeS005G011082F04LogY) = N3.frac (2530220758249594254289) (4617006043272515494966225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G011082F04LogY ^ 2) = (q11EdgeS005G011082F04LogY * q11EdgeS005G011082F04LogY) := pow_two q11EdgeS005G011082F04LogY
  have hBridge39 : (q11EdgeS005G011082F04LogY ^ 2) = N3.frac (2530220758249594254289) (4617006043272515494966225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (4617006043272515494966225 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (4617006043272515494966225 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 4617006043272515494966225 - (2530220758249594254289 : Int) * 1) * (4617006043272515494966225 : Int) = (4614475822514265900711936 : Int) * 1 * 4617006043272515494966225 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G011082F04LogY ^ 2)) = N3.frac (4614475822514265900711936) (4617006043272515494966225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (20813392753591822239885645157766885099757465630718596535861075530917057436076095818602879848444293678568045213934376235276607999989323909133785903198677978515625 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (4617006043272515494966225 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (20801986557043417300828932096630526902279512644486354679141778915642404028211371424910743898550268360506305836837619384505075223175839964691082877337600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (4614475822514265900711936 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (13198655509128795690605953127851399262083918594494270269104340427568334481879654175686014185920777682360408000726446044146872001475070457687 : Int) * 4617006043272515494966225 * (20801986557043417300828932096630526902279512644486354679141778915642404028211371424910743898550268360506305836837619384505075223175839964691082877337600000000000 : Int) = (13198655509128795690605953127851399262083918594494270269104340427568334481879654175686014185920777682360408000726446044146872001475070457687 : Int) * 20813392753591822239885645157766885099757465630718596535861075530917057436076095818602879848444293678568045213934376235276607999989323909133785903198677978515625 * (4614475822514265900711936 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G011082F04LogY) * q11EdgeS005G011082F04LogP6) / ((1 : Rat) - (q11EdgeS005G011082F04LogY ^ 2))) = N3.frac (13198655509128795690605953127851399262083918594494270269104340427568334481879654175686014185920777682360408000726446044146872001475070457687) (20801986557043417300828932096630526902279512644486354679141778915642404028211371424910743898550268360506305836837619384505075223175839964691082877337600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (20801986557043417300828932096630526902279512644486354679141778915642404028211371424910743898550268360506305836837619384505075223175839964691082877337600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (10400993278521708650414466048315263451139756322243177339570889457821202014105685712455371949275134180253152918418809692252537611587919982345541438668800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (13198655509128795690605953127851399262083918594494270269104340427568334481879654175686014185920777682360408000726446044146872001475070457687 : Int) * (10400993278521708650414466048315263451139756322243177339570889457821202014105685712455371949275134180253152918418809692252537611587919982345541438668800000000000 : Int) = (13198655509128795690605953127851399262083918594494270269104340427568334481879654175686014185920777682360408000726446044146872001475070457687 : Int) * 1 * 20801986557043417300828932096630526902279512644486354679141778915642404028211371424910743898550268360506305836837619384505075223175839964691082877337600000000000 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G011082F04LogY) * q11EdgeS005G011082F04LogP6) / ((1 : Rat) - (q11EdgeS005G011082F04LogY ^ 2)))) = N3.frac (13198655509128795690605953127851399262083918594494270269104340427568334481879654175686014185920777682360408000726446044146872001475070457687) (10400993278521708650414466048315263451139756322243177339570889457821202014105685712455371949275134180253152918418809692252537611587919982345541438668800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS005G011082F04LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS005G011082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS005G011082F04LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G011082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((524605164005 : Int) * 1099511627776 - (1049210328009 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G011082F04LogUp - q11EdgeS005G011082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1049210328009 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1049210328009 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (1049210328009 : Int) = (1 : Int) * 1099511627776 * (1049210328009 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G011082F04LogUp - q11EdgeS005G011082F04LogDown) / q11EdgeS005G011082F04LogDown) = N3.frac (1) (1049210328009) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (3124033419721427316870059118465004047301710605685406903634462525223119481035268808129376148563647170880518850751784847463264430978955078125 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (10400993278521708650414466048315263451139756322243177339570889457821202014105685712455371949275134180253152918418809692252537611587919982345541438668800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (480525889467702939649148331432165171442656742087634793088175092951339533051682679915438184056511199127695664830949007782067237655361903184364014466498560000000000 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-146293154845109398916735753805653506965391244605233421248985078970075041431935674499648204915775626658554079854243049229189344308588964808 : Int) * 10400993278521708650414466048315263451139756322243177339570889457821202014105685712455371949275134180253152918418809692252537611587919982345541438668800000000000 - (13198655509128795690605953127851399262083918594494270269104340427568334481879654175686014185920777682360408000726446044146872001475070457687 : Int) * 3124033419721427316870059118465004047301710605685406903634462525223119481035268808129376148563647170880518850751784847463264430978955078125) * (480525889467702939649148331432165171442656742087634793088175092951339533051682679915438184056511199127695664830949007782067237655361903184364014466498560000000000 : Int) = (-22502207534403101910297812425165568271623811716854484293032476377536696517324273330055644458899618880842486262836365858770000646224256105900365450559282936796749 : Int) * 3124033419721427316870059118465004047301710605685406903634462525223119481035268808129376148563647170880518850751784847463264430978955078125 * 10400993278521708650414466048315263451139756322243177339570889457821202014105685712455371949275134180253152918418809692252537611587919982345541438668800000000000 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G011082F04LogY * q11EdgeS005G011082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G011082F04LogY) * q11EdgeS005G011082F04LogP6) / ((1 : Rat) - (q11EdgeS005G011082F04LogY ^ 2))))) = N3.frac (-22502207534403101910297812425165568271623811716854484293032476377536696517324273330055644458899618880842486262836365858770000646224256105900365450559282936796749) (480525889467702939649148331432165171442656742087634793088175092951339533051682679915438184056511199127695664830949007782067237655361903184364014466498560000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G011082F04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (480525889467702939649148331432165171442656742087634793088175092951339533051682679915438184056511199127695664830949007782067237655361903184364014466498560000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (4692635639333036520011214174142238002369694746949558526251709892102925127457838671049201016176867178981402976864736404121750367728143585784804828774400000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-22502207534403101910297812425165568271623811716854484293032476377536696517324273330055644458899618880842486262836365858770000646224256105900365450559282936796749 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 480525889467702939649148331432165171442656742087634793088175092951339533051682679915438184056511199127695664830949007782067237655361903184364014466498560000000000) * (4692635639333036520011214174142238002369694746949558526251709892102925127457838671049201016176867178981402976864736404121750367728143585784804828774400000000000000000000 : Int) = (16043687693540898006559075039988299613754017764275866921930048461689673371110172838450500161575272456263279899038743058308556024523332233560788970630055196655529812489499 : Int) * 480525889467702939649148331432165171442656742087634793088175092951339533051682679915438184056511199127695664830949007782067237655361903184364014466498560000000000 * 200000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G011082F04LogY * q11EdgeS005G011082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G011082F04LogY) * q11EdgeS005G011082F04LogP6) / ((1 : Rat) - (q11EdgeS005G011082F04LogY ^ 2))))) + ((q11EdgeS005G011082F04LogK : Rat) * L2.lo)) = N3.frac (16043687693540898006559075039988299613754017764275866921930048461689673371110172838450500161575272456263279899038743058308556024523332233560788970630055196655529812489499) (4692635639333036520011214174142238002369694746949558526251709892102925127457838671049201016176867178981402976864736404121750367728143585784804828774400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (3124033419721427316870059118465004047301710605685406903634462525223119481035268808129376148563647170880518850751784847463264430978955078125 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (10400993278521708650414466048315263451139756322243177339570889457821202014105685712455371949275134180253152918418809692252537611587919982345541438668800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (2402629447338514698245741657160825857213283710438173965440875464756697665258413399577190920282555995638478324154745038910336188276809515921820072332492800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-146293154845109398916735753805653506965391244605233421248985078970075041431935674499648204915775626658554079854243049229189344308588964808 : Int) * 10400993278521708650414466048315263451139756322243177339570889457821202014105685712455371949275134180253152918418809692252537611587919982345541438668800000000000 + (13198655509128795690605953127851399262083918594494270269104340427568334481879654175686014185920777682360408000726446044146872001475070457687 : Int) * 3124033419721427316870059118465004047301710605685406903634462525223119481035268808129376148563647170880518850751784847463264430978955078125) * (2402629447338514698245741657160825857213283710438173965440875464756697665258413399577190920282555995638478324154745038910336188276809515921820072332492800000000000 : Int) = (-112511037672015509545391283280610337749059108239205075006079611497027129722295161372741651763869694175045492760286430004599494734785662457105972388114932132532351 : Int) * 3124033419721427316870059118465004047301710605685406903634462525223119481035268808129376148563647170880518850751784847463264430978955078125 * 10400993278521708650414466048315263451139756322243177339570889457821202014105685712455371949275134180253152918418809692252537611587919982345541438668800000000000 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G011082F04LogY * q11EdgeS005G011082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G011082F04LogY) * q11EdgeS005G011082F04LogP6) / ((1 : Rat) - (q11EdgeS005G011082F04LogY ^ 2))))) = N3.frac (-112511037672015509545391283280610337749059108239205075006079611497027129722295161372741651763869694175045492760286430004599494734785662457105972388114932132532351) (2402629447338514698245741657160825857213283710438173965440875464756697665258413399577190920282555995638478324154745038910336188276809515921820072332492800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (2402629447338514698245741657160825857213283710438173965440875464756697665258413399577190920282555995638478324154745038910336188276809515921820072332492800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1049210328009 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (2402629447338514698245741657160825857213283710438173965440875464756697665258413399577190920282555995638478324154745038910336188276809515921820072332492800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-112511037672015509545391283280610337749059108239205075006079611497027129722295161372741651763869694175045492760286430004599494734785662457105972388114932132532351 : Int) * 1049210328009 + (1 : Int) * 2402629447338514698245741657160825857213283710438173965440875464756697665258413399577190920282555995638478324154745038910336188276809515921820072332492800000000000) * (2402629447338514698245741657160825857213283710438173965440875464756697665258413399577190920282555995638478324154745038910336188276809515921820072332492800000000000 : Int) = (-112511037669725568831694929700851757184511902760178987053648648413837772481229199000620568584608327647905089223490312332067796228804551964527043522015732132532351 : Int) * 2402629447338514698245741657160825857213283710438173965440875464756697665258413399577190920282555995638478324154745038910336188276809515921820072332492800000000000 * 1049210328009 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G011082F04LogY * q11EdgeS005G011082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G011082F04LogY) * q11EdgeS005G011082F04LogP6) / ((1 : Rat) - (q11EdgeS005G011082F04LogY ^ 2))))) + ((q11EdgeS005G011082F04LogUp - q11EdgeS005G011082F04LogDown) / q11EdgeS005G011082F04LogDown)) = N3.frac (-112511037669725568831694929700851757184511902760178987053648648413837772481229199000620568584608327647905089223490312332067796228804551964527043522015732132532351) (2402629447338514698245741657160825857213283710438173965440875464756697665258413399577190920282555995638478324154745038910336188276809515921820072332492800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G011082F04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (2402629447338514698245741657160825857213283710438173965440875464756697665258413399577190920282555995638478324154745038910336188276809515921820072332492800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (4692635639333036520011214174142238002369694746949558526251709892102925127457838671049201016176867178981402976864736404121750367728143585784804828774400000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-112511037669725568831694929700851757184511902760178987053648648413837772481229199000620568584608327647905089223490312332067796228804551964527043522015732132532351 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 2402629447338514698245741657160825857213283710438173965440875464756697665258413399577190920282555995638478324154745038910336188276809515921820072332492800000000000) * (4692635639333036520011214174142238002369694746949558526251709892102925127457838671049201016176867178981402976864736404121750367728143585784804828774400000000000000000000 : Int) = (16043687693545370547050886133077496210755650311365510601026884696115526066291025465351752392114690100314438681640509263269443912459055776059864096942876935192757340539621 : Int) * 2402629447338514698245741657160825857213283710438173965440875464756697665258413399577190920282555995638478324154745038910336188276809515921820072332492800000000000 * 100000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G011082F04LogY * q11EdgeS005G011082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G011082F04LogY) * q11EdgeS005G011082F04LogP6) / ((1 : Rat) - (q11EdgeS005G011082F04LogY ^ 2))))) + ((q11EdgeS005G011082F04LogUp - q11EdgeS005G011082F04LogDown) / q11EdgeS005G011082F04LogDown)) + ((q11EdgeS005G011082F04LogK : Rat) * L2.hi)) = N3.frac (16043687693545370547050886133077496210755650311365510601026884696115526066291025465351752392114690100314438681640509263269443912459055776059864096942876935192757340539621) (4692635639333036520011214174142238002369694746949558526251709892102925127457838671049201016176867178981402976864736404121750367728143585784804828774400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (4692635639333036520011214174142238002369694746949558526251709892102925127457838671049201016176867178981402976864736404121750367728143585784804828774400000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (3759128670378 : Int) * 4692635639333036520011214174142238002369694746949558526251709892102925127457838671049201016176867178981402976864736404121750367728143585784804828774400000000000000000000 ≤ (16043687693540898006559075039988299613754017764275866921930048461689673371110172838450500161575272456263279899038743058308556024523332233560788970630055196655529812489499 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (16043687693540898006559075039988299613754017764275866921930048461689673371110172838450500161575272456263279899038743058308556024523332233560788970630055196655529812489499 : Int) * 1099511627776 < ((3759128670378 : Int)+1) * 4692635639333036520011214174142238002369694746949558526251709892102925127457838671049201016176867178981402976864736404121750367728143585784804828774400000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G011082F04LogY * q11EdgeS005G011082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G011082F04LogY) * q11EdgeS005G011082F04LogP6) / ((1 : Rat) - (q11EdgeS005G011082F04LogY ^ 2))))) + ((q11EdgeS005G011082F04LogK : Rat) * L2.lo))) = N3.frac (3759128670378) 1099511627776 := root129_rdn_cert (3759128670378 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (4692635639333036520011214174142238002369694746949558526251709892102925127457838671049201016176867178981402976864736404121750367728143585784804828774400000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((3759128670380 : Int)-1) * 4692635639333036520011214174142238002369694746949558526251709892102925127457838671049201016176867178981402976864736404121750367728143585784804828774400000000000000000000 < (16043687693545370547050886133077496210755650311365510601026884696115526066291025465351752392114690100314438681640509263269443912459055776059864096942876935192757340539621 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (16043687693545370547050886133077496210755650311365510601026884696115526066291025465351752392114690100314438681640509263269443912459055776059864096942876935192757340539621 : Int) * 1099511627776 ≤ (3759128670380 : Int) * 4692635639333036520011214174142238002369694746949558526251709892102925127457838671049201016176867178981402976864736404121750367728143585784804828774400000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G011082F04LogY * q11EdgeS005G011082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G011082F04LogY) * q11EdgeS005G011082F04LogP6) / ((1 : Rat) - (q11EdgeS005G011082F04LogY ^ 2))))) + ((q11EdgeS005G011082F04LogUp - q11EdgeS005G011082F04LogDown) / q11EdgeS005G011082F04LogDown)) + ((q11EdgeS005G011082F04LogK : Rat) * L2.hi))) = N3.frac (3759128670380) 1099511627776 := root129_rup_cert (3759128670380 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G011082F04LogPositive.lo = N3.frac (1879564335189) (549755813888) := by simp only [q11EdgeS005G011082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G011082F04LogPositive.hi = N3.frac (939782167595) (274877906944) := by simp only [q11EdgeS005G011082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (3759128670378 : Int) * 549755813888 = (1879564335189 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G011082F04LogY * q11EdgeS005G011082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G011082F04LogY) * q11EdgeS005G011082F04LogP6) / ((1 : Rat) - (q11EdgeS005G011082F04LogY ^ 2))))) + ((q11EdgeS005G011082F04LogK : Rat) * L2.lo))) = q11EdgeS005G011082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (3759128670380 : Int) * 274877906944 = (939782167595 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G011082F04LogY * q11EdgeS005G011082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G011082F04LogY) * q11EdgeS005G011082F04LogP6) / ((1 : Rat) - (q11EdgeS005G011082F04LogY ^ 2))))) + ((q11EdgeS005G011082F04LogUp - q11EdgeS005G011082F04LogDown) / q11EdgeS005G011082F04LogDown)) + ((q11EdgeS005G011082F04LogK : Rat) * L2.hi))) = q11EdgeS005G011082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G011082F04LogValue : QI := ⟨((1879564335189 : Rat) / 549755813888), ((939782167595 : Rat) / 274877906944)⟩
theorem q11EdgeS005G011082F04LogValue_exact : logI q11EdgeS005G011082F04LogArgument = q11EdgeS005G011082F04LogValue := by
  refine q11LogI082_exact q11EdgeS005G011082F04LogArgument q11EdgeS005G011082F04LogK q11EdgeS005G011082F04LogPositive q11EdgeS005G011082F04LogValue q11EdgeS005G011082F04LogK_exact q11EdgeS005G011082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G011082F04LogArgument = N3.frac (17354965382828411635464673936901388967217801) (568343690507555038615793327924970025000000) := by simp only [q11EdgeS005G011082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (568343690507555038615793327924970025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 568343690507555038615793327924970025000000 < (17354965382828411635464673936901388967217801 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G011082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G011082F04LogPositive.lo = N3.frac (1879564335189) (549755813888) := by simp only [q11EdgeS005G011082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G011082F04LogPositive.hi = N3.frac (939782167595) (274877906944) := by simp only [q11EdgeS005G011082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G011082F04LogValue.lo = N3.frac (1879564335189) (549755813888) := by simp only [q11EdgeS005G011082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G011082F04LogValue.hi = N3.frac (939782167595) (274877906944) := by simp only [q11EdgeS005G011082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1879564335189 : Int) * 549755813888 = (1879564335189 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G011082F04LogPositive.lo = q11EdgeS005G011082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (939782167595 : Int) * 274877906944 = (939782167595 : Int) * 274877906944 := by decide +kernel
  have hBridge20 : q11EdgeS005G011082F04LogPositive.hi = q11EdgeS005G011082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G011082F04AtanMagnitude : Rat := ((4078189638573896652349 : Rat) / 850490831612500000000)
def q11EdgeS005G011082F04AtanReduced : Rat := ((850490831612500000000 : Rat) / 4078189638573896652349)
def q11EdgeS005G011082F04AtanRatio : Rat := ((-676226312123896652349 : Rat) / 17163249385908086609396)
def q11EdgeS005G011082F04AtanDown : Rat := ((-43320392105 : Rat) / 1099511627776)
def q11EdgeS005G011082F04AtanUp : Rat := ((-5415049013 : Rat) / 137438953472)
def q11EdgeS005G011082F04AtanIndex : Nat := 1
theorem q11EdgeS005G011082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G011082F04AtanArgument = q11EdgeS005G011082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS005G011082F04AtanArgument = N3.frac (4078189638573896652349) (850490831612500000000) := by simp only [q11EdgeS005G011082F04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (850490831612500000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 850490831612500000000 ≤ (4078189638573896652349 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G011082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G011082F04AtanMagnitude = N3.frac (4078189638573896652349) (850490831612500000000) := by simp only [q11EdgeS005G011082F04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (850490831612500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (850490831612500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (4078189638573896652349 : Int) * 850490831612500000000 = (4078189638573896652349 : Int) * 850490831612500000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G011082F04AtanArgument = q11EdgeS005G011082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G011082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS005G011082F04AtanMagnitude = q11EdgeS005G011082F04AtanReduced := by
  have hBridge1 : q11EdgeS005G011082F04AtanMagnitude = N3.frac (4078189638573896652349) (850490831612500000000) := by simp only [q11EdgeS005G011082F04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (850490831612500000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 850490831612500000000 < (4078189638573896652349 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G011082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (850490831612500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4078189638573896652349 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (4078189638573896652349 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 850490831612500000000 * (4078189638573896652349 : Int) = (850490831612500000000 : Int) * 1 * (4078189638573896652349 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G011082F04AtanMagnitude) = N3.frac (850490831612500000000) (4078189638573896652349) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G011082F04AtanReduced = N3.frac (850490831612500000000) (4078189638573896652349) := by simp only [q11EdgeS005G011082F04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (4078189638573896652349 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (4078189638573896652349 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (850490831612500000000 : Int) * 4078189638573896652349 = (850490831612500000000 : Int) * 4078189638573896652349 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G011082F04AtanMagnitude) = q11EdgeS005G011082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G011082F04AtanIndex_exact : atIdx q11EdgeS005G011082F04AtanReduced = q11EdgeS005G011082F04AtanIndex := by
  have hBridge1 : q11EdgeS005G011082F04AtanReduced = N3.frac (850490831612500000000) (4078189638573896652349) := by simp only [q11EdgeS005G011082F04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (4078189638573896652349 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 4078189638573896652349 ≤ (850490831612500000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G011082F04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (4078189638573896652349 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (850490831612500000000 : Int) * 8 < (3 : Int) * 4078189638573896652349 := by decide +kernel
  have hBridge25 : q11EdgeS005G011082F04AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G011082F04AtanIndex]
theorem q11EdgeS005G011082F04AtanRatio_exact : (q11EdgeS005G011082F04AtanReduced - (q11EdgeS005G011082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS005G011082F04AtanReduced * ((q11EdgeS005G011082F04AtanIndex : Rat) / 4)) = q11EdgeS005G011082F04AtanRatio := by
  have hBridge1 : q11EdgeS005G011082F04AtanReduced = N3.frac (850490831612500000000) (4078189638573896652349) := by simp only [q11EdgeS005G011082F04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G011082F04AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G011082F04AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G011082F04AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G011082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (4078189638573896652349 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (16312758554295586609396 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((850490831612500000000 : Int) * 4 - (1 : Int) * 4078189638573896652349) * (16312758554295586609396 : Int) = (-676226312123896652349 : Int) * 4078189638573896652349 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G011082F04AtanReduced - ((q11EdgeS005G011082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (-676226312123896652349) (16312758554295586609396) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (4078189638573896652349 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4078189638573896652349 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (850490831612500000000 : Int) * (1 : Int) * (4078189638573896652349 : Int) = (212622707903125000000 : Int) * 4078189638573896652349 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G011082F04AtanReduced * ((q11EdgeS005G011082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (212622707903125000000) (4078189638573896652349) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (4078189638573896652349 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4078189638573896652349 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 4078189638573896652349 + (212622707903125000000 : Int) * 1) * (4078189638573896652349 : Int) = (4290812346477021652349 : Int) * 1 * 4078189638573896652349 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G011082F04AtanReduced * ((q11EdgeS005G011082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (4290812346477021652349) (4078189638573896652349) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (16312758554295586609396 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (4078189638573896652349 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (17163249385908086609396 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (4290812346477021652349 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-676226312123896652349 : Int) * 4078189638573896652349 * (17163249385908086609396 : Int) = (-676226312123896652349 : Int) * 16312758554295586609396 * (4290812346477021652349 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G011082F04AtanReduced - ((q11EdgeS005G011082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G011082F04AtanReduced * ((q11EdgeS005G011082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-676226312123896652349) (17163249385908086609396) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G011082F04AtanRatio = N3.frac (-676226312123896652349) (17163249385908086609396) := by simp only [q11EdgeS005G011082F04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (17163249385908086609396 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (17163249385908086609396 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-676226312123896652349 : Int) * 17163249385908086609396 = (-676226312123896652349 : Int) * 17163249385908086609396 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G011082F04AtanReduced - ((q11EdgeS005G011082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G011082F04AtanReduced * ((q11EdgeS005G011082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G011082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G011082F04AtanDown_exact : rdn q11EdgeS005G011082F04AtanRatio = q11EdgeS005G011082F04AtanDown := by
  have hBridge1 : q11EdgeS005G011082F04AtanRatio = N3.frac (-676226312123896652349) (17163249385908086609396) := by simp only [q11EdgeS005G011082F04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (17163249385908086609396 : Nat) := by decide +kernel
  have hInt3 : (-43320392105 : Int) * 17163249385908086609396 ≤ (-676226312123896652349 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-676226312123896652349 : Int) * 1099511627776 < ((-43320392105 : Int)+1) * 17163249385908086609396 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G011082F04AtanRatio) = N3.frac (-43320392105) 1099511627776 := root129_rdn_cert (-43320392105 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G011082F04AtanDown = N3.frac (-43320392105) (1099511627776) := by simp only [q11EdgeS005G011082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-43320392105 : Int) * 1099511627776 = (-43320392105 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G011082F04AtanRatio) = q11EdgeS005G011082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G011082F04AtanUp_exact : rup q11EdgeS005G011082F04AtanRatio = q11EdgeS005G011082F04AtanUp := by
  have hBridge1 : q11EdgeS005G011082F04AtanRatio = N3.frac (-676226312123896652349) (17163249385908086609396) := by simp only [q11EdgeS005G011082F04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (17163249385908086609396 : Nat) := by decide +kernel
  have hInt3 : ((-43320392104 : Int)-1) * 17163249385908086609396 < (-676226312123896652349 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-676226312123896652349 : Int) * 1099511627776 ≤ (-43320392104 : Int) * 17163249385908086609396 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G011082F04AtanRatio) = N3.frac (-43320392104) 1099511627776 := root129_rup_cert (-43320392104 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G011082F04AtanUp = N3.frac (-5415049013) (137438953472) := by simp only [q11EdgeS005G011082F04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-43320392104 : Int) * 137438953472 = (-5415049013 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G011082F04AtanRatio) = q11EdgeS005G011082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G011082F04AtanH0 : Rat := ((1788574060344197126696797598025133288789957443955783545479731075707263050253818113366249791197035453757613744803421093563793 : Rat) / (693 * 2 ^ 400))
def q11EdgeS005G011082F04AtanH1 : Rat := ((492953949251810828442693450717680827872090329257952251954491174800793418371175668115209607880532991 : Rat) / (693 * 2 ^ 320))
def q11EdgeS005G011082F04AtanH2 : Rat := ((1223068998503284092351879307780821126828306621257520537281290005206728259893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G011082F04AtanH3 : Rat := ((144514191119228516258736489810423762057266798343199 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G011082F04AtanH4 : Rat := ((13281294108411742404788711 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G011082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G011082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G011082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G011082F04AtanP1 : Rat := ((1876656372130946331025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G011082F04AtanP2 : Rat := ((3521839139059684917033322024208908877550625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G011082F04AtanP3 : Rat := ((6609281861936523701582985621437632150960231004466305332445640625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G011082F04AtanP4 : Rat := ((12403350921412662674635404833420556128384170949155473542153002894049462030099437890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G011082F04AtanP5 : Rat := ((23276827542445317945415636544657754806617777601496893489037144562693760210120149768776214820192208994140625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G011082F04AtanP6 : Rat := ((43682606730523121548415084351609806941240721660568678270862312238589023723389313939344576870999290708601114423385220566650390625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G011082F04AtanH6_exact : hsum (-q11EdgeS005G011082F04AtanDown ^ 2) 6 0 = q11EdgeS005G011082F04AtanH6 := by
  have hBridge1 : q11EdgeS005G011082F04AtanDown = N3.frac (-43320392105) (1099511627776) := by simp only [q11EdgeS005G011082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-43320392105 : Int) * (-43320392105 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1876656372130946331025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G011082F04AtanDown * q11EdgeS005G011082F04AtanDown) = N3.frac (1876656372130946331025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082F04AtanDown ^ 2) = (q11EdgeS005G011082F04AtanDown * q11EdgeS005G011082F04AtanDown) := pow_two q11EdgeS005G011082F04AtanDown
  have hBridge8 : (q11EdgeS005G011082F04AtanDown ^ 2) = N3.frac (1876656372130946331025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G011082F04AtanDown ^ 2)) = N3.frac (-1876656372130946331025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1876656372130946331025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G011082F04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G011082F04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G011082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G011082F04AtanH5_exact : hsum (-q11EdgeS005G011082F04AtanDown ^ 2) 5 1 = q11EdgeS005G011082F04AtanH5 := by
  have hBridge1 : q11EdgeS005G011082F04AtanDown = N3.frac (-43320392105) (1099511627776) := by simp only [q11EdgeS005G011082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-43320392105 : Int) * (-43320392105 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1876656372130946331025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G011082F04AtanDown * q11EdgeS005G011082F04AtanDown) = N3.frac (1876656372130946331025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082F04AtanDown ^ 2) = (q11EdgeS005G011082F04AtanDown * q11EdgeS005G011082F04AtanDown) := pow_two q11EdgeS005G011082F04AtanDown
  have hBridge8 : (q11EdgeS005G011082F04AtanDown ^ 2) = N3.frac (1876656372130946331025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G011082F04AtanDown ^ 2)) = N3.frac (-1876656372130946331025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1876656372130946331025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G011082F04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G011082F04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G011082F04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G011082F04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-1876656372130946331025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G011082F04AtanDown ^ 2)) * q11EdgeS005G011082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G011082F04AtanDown ^ 2)) * q11EdgeS005G011082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G011082F04AtanDown ^ 2)) * q11EdgeS005G011082F04AtanH6)) = q11EdgeS005G011082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G011082F04AtanDown ^ 2) 5 0 q11EdgeS005G011082F04AtanH6 q11EdgeS005G011082F04AtanH5 q11EdgeS005G011082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_84dd61fd1ef66ecf : q11EdgeS005G011082F04AtanH4 = N3.frac (13281294108411742404788711) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G011082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082F04AtanH4_exact : hsum (-q11EdgeS005G011082F04AtanDown ^ 2) 4 2 = q11EdgeS005G011082F04AtanH4 := by
  have hBridge1 : q11EdgeS005G011082F04AtanDown = N3.frac (-43320392105) (1099511627776) := by simp only [q11EdgeS005G011082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-43320392105 : Int) * (-43320392105 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1876656372130946331025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G011082F04AtanDown * q11EdgeS005G011082F04AtanDown) = N3.frac (1876656372130946331025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082F04AtanDown ^ 2) = (q11EdgeS005G011082F04AtanDown * q11EdgeS005G011082F04AtanDown) := pow_two q11EdgeS005G011082F04AtanDown
  have hBridge8 : (q11EdgeS005G011082F04AtanDown ^ 2) = N3.frac (1876656372130946331025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G011082F04AtanDown ^ 2)) = N3.frac (-1876656372130946331025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1876656372130946331025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G011082F04AtanH4 = N3.frac (13281294108411742404788711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_84dd61fd1ef66ecf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G011082F04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G011082F04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1876656372130946331025 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1876656372130946331025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G011082F04AtanDown ^ 2)) * q11EdgeS005G011082F04AtanH5) = N3.frac (-1876656372130946331025) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1876656372130946331025 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13281294108411742404788711 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G011082F04AtanDown ^ 2)) * q11EdgeS005G011082F04AtanH5)) = N3.frac (13281294108411742404788711) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13281294108411742404788711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13281294108411742404788711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G011082F04AtanDown ^ 2)) * q11EdgeS005G011082F04AtanH5)) = q11EdgeS005G011082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G011082F04AtanDown ^ 2) 4 1 q11EdgeS005G011082F04AtanH5 q11EdgeS005G011082F04AtanH4 q11EdgeS005G011082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_96431b22eebcb74e : q11EdgeS005G011082F04AtanH3 = N3.frac (144514191119228516258736489810423762057266798343199) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G011082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082F04AtanH3_exact : hsum (-q11EdgeS005G011082F04AtanDown ^ 2) 3 3 = q11EdgeS005G011082F04AtanH3 := by
  have hBridge1 : q11EdgeS005G011082F04AtanDown = N3.frac (-43320392105) (1099511627776) := by simp only [q11EdgeS005G011082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-43320392105 : Int) * (-43320392105 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1876656372130946331025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G011082F04AtanDown * q11EdgeS005G011082F04AtanDown) = N3.frac (1876656372130946331025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082F04AtanDown ^ 2) = (q11EdgeS005G011082F04AtanDown * q11EdgeS005G011082F04AtanDown) := pow_two q11EdgeS005G011082F04AtanDown
  have hBridge8 : (q11EdgeS005G011082F04AtanDown ^ 2) = N3.frac (1876656372130946331025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G011082F04AtanDown ^ 2)) = N3.frac (-1876656372130946331025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1876656372130946331025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G011082F04AtanH3 = N3.frac (144514191119228516258736489810423762057266798343199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_96431b22eebcb74e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G011082F04AtanH4 = N3.frac (13281294108411742404788711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_84dd61fd1ef66ecf
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1876656372130946331025 : Int) * (13281294108411742404788711 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-24924425218696091918329804069750984095789058775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G011082F04AtanDown ^ 2)) * q11EdgeS005G011082F04AtanH4) = N3.frac (-24924425218696091918329804069750984095789058775) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-24924425218696091918329804069750984095789058775 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144514191119228516258736489810423762057266798343199 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G011082F04AtanDown ^ 2)) * q11EdgeS005G011082F04AtanH4)) = N3.frac (144514191119228516258736489810423762057266798343199) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144514191119228516258736489810423762057266798343199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144514191119228516258736489810423762057266798343199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G011082F04AtanDown ^ 2)) * q11EdgeS005G011082F04AtanH4)) = q11EdgeS005G011082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G011082F04AtanDown ^ 2) 3 2 q11EdgeS005G011082F04AtanH4 q11EdgeS005G011082F04AtanH3 q11EdgeS005G011082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_537c2a15d4ffad52 : q11EdgeS005G011082F04AtanH2 = N3.frac (1223068998503284092351879307780821126828306621257520537281290005206728259893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G011082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082F04AtanH2_exact : hsum (-q11EdgeS005G011082F04AtanDown ^ 2) 2 4 = q11EdgeS005G011082F04AtanH2 := by
  have hBridge1 : q11EdgeS005G011082F04AtanDown = N3.frac (-43320392105) (1099511627776) := by simp only [q11EdgeS005G011082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-43320392105 : Int) * (-43320392105 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1876656372130946331025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G011082F04AtanDown * q11EdgeS005G011082F04AtanDown) = N3.frac (1876656372130946331025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082F04AtanDown ^ 2) = (q11EdgeS005G011082F04AtanDown * q11EdgeS005G011082F04AtanDown) := pow_two q11EdgeS005G011082F04AtanDown
  have hBridge8 : (q11EdgeS005G011082F04AtanDown ^ 2) = N3.frac (1876656372130946331025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G011082F04AtanDown ^ 2)) = N3.frac (-1876656372130946331025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1876656372130946331025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G011082F04AtanH2 = N3.frac (1223068998503284092351879307780821126828306621257520537281290005206728259893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_537c2a15d4ffad52
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G011082F04AtanH3 = N3.frac (144514191119228516258736489810423762057266798343199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_96431b22eebcb74e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1876656372130946331025 : Int) * (144514191119228516258736489810423762057266798343199 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-271203477627249609869172046804280928027943855456680139396618457811448975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G011082F04AtanDown ^ 2)) * q11EdgeS005G011082F04AtanH3) = N3.frac (-271203477627249609869172046804280928027943855456680139396618457811448975) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-271203477627249609869172046804280928027943855456680139396618457811448975 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223068998503284092351879307780821126828306621257520537281290005206728259893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G011082F04AtanDown ^ 2)) * q11EdgeS005G011082F04AtanH3)) = N3.frac (1223068998503284092351879307780821126828306621257520537281290005206728259893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223068998503284092351879307780821126828306621257520537281290005206728259893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223068998503284092351879307780821126828306621257520537281290005206728259893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G011082F04AtanDown ^ 2)) * q11EdgeS005G011082F04AtanH3)) = q11EdgeS005G011082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G011082F04AtanDown ^ 2) 2 3 q11EdgeS005G011082F04AtanH3 q11EdgeS005G011082F04AtanH2 q11EdgeS005G011082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_0e2ceb9558829d16 : q11EdgeS005G011082F04AtanH1 = N3.frac (492953949251810828442693450717680827872090329257952251954491174800793418371175668115209607880532991) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G011082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082F04AtanH1_exact : hsum (-q11EdgeS005G011082F04AtanDown ^ 2) 1 5 = q11EdgeS005G011082F04AtanH1 := by
  have hBridge1 : q11EdgeS005G011082F04AtanDown = N3.frac (-43320392105) (1099511627776) := by simp only [q11EdgeS005G011082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-43320392105 : Int) * (-43320392105 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1876656372130946331025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G011082F04AtanDown * q11EdgeS005G011082F04AtanDown) = N3.frac (1876656372130946331025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082F04AtanDown ^ 2) = (q11EdgeS005G011082F04AtanDown * q11EdgeS005G011082F04AtanDown) := pow_two q11EdgeS005G011082F04AtanDown
  have hBridge8 : (q11EdgeS005G011082F04AtanDown ^ 2) = N3.frac (1876656372130946331025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G011082F04AtanDown ^ 2)) = N3.frac (-1876656372130946331025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1876656372130946331025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G011082F04AtanH1 = N3.frac (492953949251810828442693450717680827872090329257952251954491174800793418371175668115209607880532991) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0e2ceb9558829d16
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G011082F04AtanH2 = N3.frac (1223068998503284092351879307780821126828306621257520537281290005206728259893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_537c2a15d4ffad52
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1876656372130946331025 : Int) * (1223068998503284092351879307780821126828306621257520537281290005206728259893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-459056045919400590556563407485710601134415406434537903275436606139338284152298940094634201816065 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G011082F04AtanDown ^ 2)) * q11EdgeS005G011082F04AtanH2) = N3.frac (-459056045919400590556563407485710601134415406434537903275436606139338284152298940094634201816065) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-459056045919400590556563407485710601134415406434537903275436606139338284152298940094634201816065 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (492953949251810828442693450717680827872090329257952251954491174800793418371175668115209607880532991 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G011082F04AtanDown ^ 2)) * q11EdgeS005G011082F04AtanH2)) = N3.frac (492953949251810828442693450717680827872090329257952251954491174800793418371175668115209607880532991) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (492953949251810828442693450717680827872090329257952251954491174800793418371175668115209607880532991 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (492953949251810828442693450717680827872090329257952251954491174800793418371175668115209607880532991 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G011082F04AtanDown ^ 2)) * q11EdgeS005G011082F04AtanH2)) = q11EdgeS005G011082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G011082F04AtanDown ^ 2) 1 4 q11EdgeS005G011082F04AtanH2 q11EdgeS005G011082F04AtanH1 q11EdgeS005G011082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_81a71a63cbb7b9fb : q11EdgeS005G011082F04AtanH0 = N3.frac (1788574060344197126696797598025133288789957443955783545479731075707263050253818113366249791197035453757613744803421093563793) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G011082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082F04AtanH0_exact : hsum (-q11EdgeS005G011082F04AtanDown ^ 2) 0 6 = q11EdgeS005G011082F04AtanH0 := by
  have hBridge1 : q11EdgeS005G011082F04AtanDown = N3.frac (-43320392105) (1099511627776) := by simp only [q11EdgeS005G011082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-43320392105 : Int) * (-43320392105 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1876656372130946331025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G011082F04AtanDown * q11EdgeS005G011082F04AtanDown) = N3.frac (1876656372130946331025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082F04AtanDown ^ 2) = (q11EdgeS005G011082F04AtanDown * q11EdgeS005G011082F04AtanDown) := pow_two q11EdgeS005G011082F04AtanDown
  have hBridge8 : (q11EdgeS005G011082F04AtanDown ^ 2) = N3.frac (1876656372130946331025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G011082F04AtanDown ^ 2)) = N3.frac (-1876656372130946331025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1876656372130946331025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G011082F04AtanH0 = N3.frac (1788574060344197126696797598025133288789957443955783545479731075707263050253818113366249791197035453757613744803421093563793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_81a71a63cbb7b9fb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G011082F04AtanH1 = N3.frac (492953949251810828442693450717680827872090329257952251954491174800793418371175668115209607880532991) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0e2ceb9558829d16
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1876656372130946331025 : Int) * (492953949251810828442693450717680827872090329257952251954491174800793418371175668115209607880532991 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-925105170030525934754388172953940120528670474868348911915858375405751803852834512094438626100063427467153373692919345775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G011082F04AtanDown ^ 2)) * q11EdgeS005G011082F04AtanH1) = N3.frac (-925105170030525934754388172953940120528670474868348911915858375405751803852834512094438626100063427467153373692919345775) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-925105170030525934754388172953940120528670474868348911915858375405751803852834512094438626100063427467153373692919345775 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1788574060344197126696797598025133288789957443955783545479731075707263050253818113366249791197035453757613744803421093563793 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G011082F04AtanDown ^ 2)) * q11EdgeS005G011082F04AtanH1)) = N3.frac (1788574060344197126696797598025133288789957443955783545479731075707263050253818113366249791197035453757613744803421093563793) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1788574060344197126696797598025133288789957443955783545479731075707263050253818113366249791197035453757613744803421093563793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1788574060344197126696797598025133288789957443955783545479731075707263050253818113366249791197035453757613744803421093563793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G011082F04AtanDown ^ 2)) * q11EdgeS005G011082F04AtanH1)) = q11EdgeS005G011082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G011082F04AtanDown ^ 2) 0 5 q11EdgeS005G011082F04AtanH1 q11EdgeS005G011082F04AtanH0 q11EdgeS005G011082F04AtanH1_exact hBridge33
theorem q11EdgeS005G011082F04AtanP0_exact : (q11EdgeS005G011082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G011082F04AtanP0 := by
  have hBridge1 : q11EdgeS005G011082F04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G011082F04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G011082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d23706e323ee3f99 : q11EdgeS005G011082F04AtanP1 = N3.frac (1876656372130946331025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G011082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082F04AtanP1_exact : (q11EdgeS005G011082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G011082F04AtanP1 := by
  have hBridge1 : q11EdgeS005G011082F04AtanP1 = N3.frac (1876656372130946331025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d23706e323ee3f99
  have hBridge2 : q11EdgeS005G011082F04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G011082F04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G011082F04AtanDown = N3.frac (-43320392105) (1099511627776) := by simp only [q11EdgeS005G011082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-43320392105 : Int) * (-43320392105 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1876656372130946331025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G011082F04AtanDown * q11EdgeS005G011082F04AtanDown) = N3.frac (1876656372130946331025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082F04AtanDown ^ 2) = (q11EdgeS005G011082F04AtanDown * q11EdgeS005G011082F04AtanDown) := pow_two q11EdgeS005G011082F04AtanDown
  have hBridge10 : (q11EdgeS005G011082F04AtanDown ^ 2) = N3.frac (1876656372130946331025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1876656372130946331025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1876656372130946331025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G011082F04AtanP0 * (q11EdgeS005G011082F04AtanDown ^ 2)) = N3.frac (1876656372130946331025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1876656372130946331025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1876656372130946331025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G011082F04AtanP0 * (q11EdgeS005G011082F04AtanDown ^ 2)) = q11EdgeS005G011082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082F04AtanDown ^ 2) 0 q11EdgeS005G011082F04AtanP0 q11EdgeS005G011082F04AtanP1 q11EdgeS005G011082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_090749829f28d0eb : q11EdgeS005G011082F04AtanP2 = N3.frac (3521839139059684917033322024208908877550625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G011082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082F04AtanP2_exact : (q11EdgeS005G011082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G011082F04AtanP2 := by
  have hBridge1 : q11EdgeS005G011082F04AtanP2 = N3.frac (3521839139059684917033322024208908877550625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_090749829f28d0eb
  have hBridge2 : q11EdgeS005G011082F04AtanP1 = N3.frac (1876656372130946331025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d23706e323ee3f99
  have hBridge3 : q11EdgeS005G011082F04AtanDown = N3.frac (-43320392105) (1099511627776) := by simp only [q11EdgeS005G011082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-43320392105 : Int) * (-43320392105 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1876656372130946331025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G011082F04AtanDown * q11EdgeS005G011082F04AtanDown) = N3.frac (1876656372130946331025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082F04AtanDown ^ 2) = (q11EdgeS005G011082F04AtanDown * q11EdgeS005G011082F04AtanDown) := pow_two q11EdgeS005G011082F04AtanDown
  have hBridge10 : (q11EdgeS005G011082F04AtanDown ^ 2) = N3.frac (1876656372130946331025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1876656372130946331025 : Int) * (1876656372130946331025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (3521839139059684917033322024208908877550625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G011082F04AtanP1 * (q11EdgeS005G011082F04AtanDown ^ 2)) = N3.frac (3521839139059684917033322024208908877550625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3521839139059684917033322024208908877550625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (3521839139059684917033322024208908877550625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G011082F04AtanP1 * (q11EdgeS005G011082F04AtanDown ^ 2)) = q11EdgeS005G011082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082F04AtanDown ^ 2) 1 q11EdgeS005G011082F04AtanP1 q11EdgeS005G011082F04AtanP2 q11EdgeS005G011082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_b61ae1043efbd66e : q11EdgeS005G011082F04AtanP3 = N3.frac (6609281861936523701582985621437632150960231004466305332445640625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G011082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082F04AtanP3_exact : (q11EdgeS005G011082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G011082F04AtanP3 := by
  have hBridge1 : q11EdgeS005G011082F04AtanP3 = N3.frac (6609281861936523701582985621437632150960231004466305332445640625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b61ae1043efbd66e
  have hBridge2 : q11EdgeS005G011082F04AtanP2 = N3.frac (3521839139059684917033322024208908877550625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_090749829f28d0eb
  have hBridge3 : q11EdgeS005G011082F04AtanDown = N3.frac (-43320392105) (1099511627776) := by simp only [q11EdgeS005G011082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-43320392105 : Int) * (-43320392105 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1876656372130946331025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G011082F04AtanDown * q11EdgeS005G011082F04AtanDown) = N3.frac (1876656372130946331025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082F04AtanDown ^ 2) = (q11EdgeS005G011082F04AtanDown * q11EdgeS005G011082F04AtanDown) := pow_two q11EdgeS005G011082F04AtanDown
  have hBridge10 : (q11EdgeS005G011082F04AtanDown ^ 2) = N3.frac (1876656372130946331025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3521839139059684917033322024208908877550625 : Int) * (1876656372130946331025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (6609281861936523701582985621437632150960231004466305332445640625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G011082F04AtanP2 * (q11EdgeS005G011082F04AtanDown ^ 2)) = N3.frac (6609281861936523701582985621437632150960231004466305332445640625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6609281861936523701582985621437632150960231004466305332445640625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (6609281861936523701582985621437632150960231004466305332445640625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G011082F04AtanP2 * (q11EdgeS005G011082F04AtanDown ^ 2)) = q11EdgeS005G011082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082F04AtanDown ^ 2) 2 q11EdgeS005G011082F04AtanP2 q11EdgeS005G011082F04AtanP3 q11EdgeS005G011082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_9a15fb95dec3bada : q11EdgeS005G011082F04AtanP4 = N3.frac (12403350921412662674635404833420556128384170949155473542153002894049462030099437890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G011082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082F04AtanP4_exact : (q11EdgeS005G011082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G011082F04AtanP4 := by
  have hBridge1 : q11EdgeS005G011082F04AtanP4 = N3.frac (12403350921412662674635404833420556128384170949155473542153002894049462030099437890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9a15fb95dec3bada
  have hBridge2 : q11EdgeS005G011082F04AtanP3 = N3.frac (6609281861936523701582985621437632150960231004466305332445640625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b61ae1043efbd66e
  have hBridge3 : q11EdgeS005G011082F04AtanDown = N3.frac (-43320392105) (1099511627776) := by simp only [q11EdgeS005G011082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-43320392105 : Int) * (-43320392105 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1876656372130946331025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G011082F04AtanDown * q11EdgeS005G011082F04AtanDown) = N3.frac (1876656372130946331025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082F04AtanDown ^ 2) = (q11EdgeS005G011082F04AtanDown * q11EdgeS005G011082F04AtanDown) := pow_two q11EdgeS005G011082F04AtanDown
  have hBridge10 : (q11EdgeS005G011082F04AtanDown ^ 2) = N3.frac (1876656372130946331025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6609281861936523701582985621437632150960231004466305332445640625 : Int) * (1876656372130946331025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (12403350921412662674635404833420556128384170949155473542153002894049462030099437890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G011082F04AtanP3 * (q11EdgeS005G011082F04AtanDown ^ 2)) = N3.frac (12403350921412662674635404833420556128384170949155473542153002894049462030099437890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12403350921412662674635404833420556128384170949155473542153002894049462030099437890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (12403350921412662674635404833420556128384170949155473542153002894049462030099437890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G011082F04AtanP3 * (q11EdgeS005G011082F04AtanDown ^ 2)) = q11EdgeS005G011082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082F04AtanDown ^ 2) 3 q11EdgeS005G011082F04AtanP3 q11EdgeS005G011082F04AtanP4 q11EdgeS005G011082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c35a4333f9bc473e : q11EdgeS005G011082F04AtanP5 = N3.frac (23276827542445317945415636544657754806617777601496893489037144562693760210120149768776214820192208994140625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G011082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082F04AtanP5_exact : (q11EdgeS005G011082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G011082F04AtanP5 := by
  have hBridge1 : q11EdgeS005G011082F04AtanP5 = N3.frac (23276827542445317945415636544657754806617777601496893489037144562693760210120149768776214820192208994140625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c35a4333f9bc473e
  have hBridge2 : q11EdgeS005G011082F04AtanP4 = N3.frac (12403350921412662674635404833420556128384170949155473542153002894049462030099437890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9a15fb95dec3bada
  have hBridge3 : q11EdgeS005G011082F04AtanDown = N3.frac (-43320392105) (1099511627776) := by simp only [q11EdgeS005G011082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-43320392105 : Int) * (-43320392105 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1876656372130946331025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G011082F04AtanDown * q11EdgeS005G011082F04AtanDown) = N3.frac (1876656372130946331025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082F04AtanDown ^ 2) = (q11EdgeS005G011082F04AtanDown * q11EdgeS005G011082F04AtanDown) := pow_two q11EdgeS005G011082F04AtanDown
  have hBridge10 : (q11EdgeS005G011082F04AtanDown ^ 2) = N3.frac (1876656372130946331025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12403350921412662674635404833420556128384170949155473542153002894049462030099437890625 : Int) * (1876656372130946331025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (23276827542445317945415636544657754806617777601496893489037144562693760210120149768776214820192208994140625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G011082F04AtanP4 * (q11EdgeS005G011082F04AtanDown ^ 2)) = N3.frac (23276827542445317945415636544657754806617777601496893489037144562693760210120149768776214820192208994140625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (23276827542445317945415636544657754806617777601496893489037144562693760210120149768776214820192208994140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (23276827542445317945415636544657754806617777601496893489037144562693760210120149768776214820192208994140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G011082F04AtanP4 * (q11EdgeS005G011082F04AtanDown ^ 2)) = q11EdgeS005G011082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082F04AtanDown ^ 2) 4 q11EdgeS005G011082F04AtanP4 q11EdgeS005G011082F04AtanP5 q11EdgeS005G011082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_987dd65480e69c7e : q11EdgeS005G011082F04AtanP6 = N3.frac (43682606730523121548415084351609806941240721660568678270862312238589023723389313939344576870999290708601114423385220566650390625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G011082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082F04AtanP6_exact : (q11EdgeS005G011082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G011082F04AtanP6 := by
  have hBridge1 : q11EdgeS005G011082F04AtanP6 = N3.frac (43682606730523121548415084351609806941240721660568678270862312238589023723389313939344576870999290708601114423385220566650390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_987dd65480e69c7e
  have hBridge2 : q11EdgeS005G011082F04AtanP5 = N3.frac (23276827542445317945415636544657754806617777601496893489037144562693760210120149768776214820192208994140625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c35a4333f9bc473e
  have hBridge3 : q11EdgeS005G011082F04AtanDown = N3.frac (-43320392105) (1099511627776) := by simp only [q11EdgeS005G011082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-43320392105 : Int) * (-43320392105 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1876656372130946331025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G011082F04AtanDown * q11EdgeS005G011082F04AtanDown) = N3.frac (1876656372130946331025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082F04AtanDown ^ 2) = (q11EdgeS005G011082F04AtanDown * q11EdgeS005G011082F04AtanDown) := pow_two q11EdgeS005G011082F04AtanDown
  have hBridge10 : (q11EdgeS005G011082F04AtanDown ^ 2) = N3.frac (1876656372130946331025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (23276827542445317945415636544657754806617777601496893489037144562693760210120149768776214820192208994140625 : Int) * (1876656372130946331025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (43682606730523121548415084351609806941240721660568678270862312238589023723389313939344576870999290708601114423385220566650390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G011082F04AtanP5 * (q11EdgeS005G011082F04AtanDown ^ 2)) = N3.frac (43682606730523121548415084351609806941240721660568678270862312238589023723389313939344576870999290708601114423385220566650390625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (43682606730523121548415084351609806941240721660568678270862312238589023723389313939344576870999290708601114423385220566650390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (43682606730523121548415084351609806941240721660568678270862312238589023723389313939344576870999290708601114423385220566650390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G011082F04AtanP5 * (q11EdgeS005G011082F04AtanDown ^ 2)) = q11EdgeS005G011082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082F04AtanDown ^ 2) 5 q11EdgeS005G011082F04AtanP5 q11EdgeS005G011082F04AtanP6 q11EdgeS005G011082F04AtanP5_exact hBridge19
def q11EdgeS005G011082F04AtanSeries : QI := ⟨((-1217705625050153195387509576765939139141057878052354640515038480488798370863812958742687573275414500498061776384836656649717411743376018099030297520259105156445 : Rat) / (9009 * 2 ^ 520)), ((-1217705625022029360074918957449025985315011395967841796671922077455511647888714599724993392773878877580344707351451234357796427492338958622977170617522139304611 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS005G011082F04AtanShifted : QI := ⟨((3031560156635624862936214206415730973412780243109103760945139213582477063498760844688873645105632018584005287842187455529277455441060434517381649541301962058778261347211878399 : Rat) / (4295825958251953125 * 2 ^ 520)), ((3031560156649035352673932588982674054671705884351816313653525036666487073935931388512829533396402123131166966555082117612765655972239343116333732600911572185245717888690348033 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G011082F04AtanPositive : QI := ⟨((20129812821811461577299036038882724402257726929580110244234257290006130080248770264095776414303485228355509859442770976797463559487492752290770039377703371958239201843455664127 : Rat) / (4295825958251953125 * 2 ^ 520)), ((20129812821824872067110479361416008338784024635769622398848442433572145017407078237757677476023779615565029988810075815260382605361934632589027218097867685849750250147565854721 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G011082F04AtanValue : QI := ⟨((750524967285 : Rat) / 549755813888), ((375262483643 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_285cbc04ef3a81d5 : q11EdgeS005G011082F04AtanSeries.lo = N3.frac (-1217705625050153195387509576765939139141057878052354640515038480488798370863812958742687573275414500498061776384836656649717411743376018099030297520259105156445) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G011082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2d76b175a00fc849 : q11EdgeS005G011082F04AtanSeries.hi = N3.frac (-1217705625022029360074918957449025985315011395967841796671922077455511647888714599724993392773878877580344707351451234357796427492338958622977170617522139304611) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G011082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082F04AtanSeries_exact : atser q11EdgeS005G011082F04AtanRatio = q11EdgeS005G011082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G011082F04AtanRatio q11EdgeS005G011082F04AtanDown q11EdgeS005G011082F04AtanUp q11EdgeS005G011082F04AtanH0 q11EdgeS005G011082F04AtanP6 q11EdgeS005G011082F04AtanSeries
    q11EdgeS005G011082F04AtanDown_exact q11EdgeS005G011082F04AtanUp_exact q11EdgeS005G011082F04AtanH0_exact q11EdgeS005G011082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G011082F04AtanDown = N3.frac (-43320392105) (1099511627776) := by simp only [q11EdgeS005G011082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G011082F04AtanUp = N3.frac (-5415049013) (137438953472) := by simp only [q11EdgeS005G011082F04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G011082F04AtanH0 = N3.frac (1788574060344197126696797598025133288789957443955783545479731075707263050253818113366249791197035453757613744803421093563793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_81a71a63cbb7b9fb
  have hBridge7 : q11EdgeS005G011082F04AtanP6 = N3.frac (43682606730523121548415084351609806941240721660568678270862312238589023723389313939344576870999290708601114423385220566650390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_987dd65480e69c7e
  have hInt8 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-43320392105 : Int) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : q11EdgeS005G011082F04AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (-43320392105 : Int) * (1788574060344197126696797598025133288789957443955783545479731075707263050253818113366249791197035453757613744803421093563793 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (-77481729602942550789919635394270947715269157458428105472689050529592075533373720444377282428029953170366423054021607918611404591054265 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G011082F04AtanDown * q11EdgeS005G011082F04AtanH0) = N3.frac (-77481729602942550789919635394270947715269157458428105472689050529592075533373720444377282428029953170366423054021607918611404591054265) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G011082F04AtanDown) = N3.frac (43320392105) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-43320392105) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (43320392105 : Int) * (43682606730523121548415084351609806941240721660568678270862312238589023723389313939344576870999290708601114423385220566650390625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1892347651734773697245916195408386524657898757529001859975348762642616819646372139419349256757003276673483572861018736409205208326416015625 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G011082F04AtanDown) * q11EdgeS005G011082F04AtanP6) = N3.frac (1892347651734773697245916195408386524657898757529001859975348762642616819646372139419349256757003276673483572861018736409205208326416015625) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1892347651734773697245916195408386524657898757529001859975348762642616819646372139419349256757003276673483572861018736409205208326416015625 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1892347651734773697245916195408386524657898757529001859975348762642616819646372139419349256757003276673483572861018736409205208326416015625 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G011082F04AtanDown) * q11EdgeS005G011082F04AtanP6) / (13 : Rat)) = N3.frac (1892347651734773697245916195408386524657898757529001859975348762642616819646372139419349256757003276673483572861018736409205208326416015625) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt33 : ((-77481729602942550789919635394270947715269157458428105472689050529592075533373720444377282428029953170366423054021607918611404591054265 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1892347651734773697245916195408386524657898757529001859975348762642616819646372139419349256757003276673483572861018736409205208326416015625 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-1217705625050153195387509576765939139141057878052354640515038480488798370863812958742687573275414500498061776384836656649717411743376018099030297520259105156445 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G011082F04AtanDown * q11EdgeS005G011082F04AtanH0) - (((-q11EdgeS005G011082F04AtanDown) * q11EdgeS005G011082F04AtanP6) / (13 : Rat))) = N3.frac (-1217705625050153195387509576765939139141057878052354640515038480488798370863812958742687573275414500498061776384836656649717411743376018099030297520259105156445) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt38 : ((-77481729602942550789919635394270947715269157458428105472689050529592075533373720444377282428029953170366423054021607918611404591054265 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1892347651734773697245916195408386524657898757529001859975348762642616819646372139419349256757003276673483572861018736409205208326416015625 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-1217705625050153192764715731461542794758218031216330917339190802553601792937979573720020661245542715262843706519630115180269179758004049435871878779846507500195 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G011082F04AtanDown * q11EdgeS005G011082F04AtanH0) + (((-q11EdgeS005G011082F04AtanDown) * q11EdgeS005G011082F04AtanP6) / (13 : Rat))) = N3.frac (-1217705625050153192764715731461542794758218031216330917339190802553601792937979573720020661245542715262843706519630115180269179758004049435871878779846507500195) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-5415049013 : Int) * 1099511627776 - (-43320392105 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := by decide +kernel
  have hBridge44 : (q11EdgeS005G011082F04AtanUp - q11EdgeS005G011082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt48 : ((-1217705625050153192764715731461542794758218031216330917339190802553601792937979573720020661245542715262843706519630115180269179758004049435871878779846507500195 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-1217705625022029360074918957449025985315011395967841796671922077455511647888714599724993392773878877580344707351451234357796427492338958622977170617522139304611 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G011082F04AtanDown * q11EdgeS005G011082F04AtanH0) + (((-q11EdgeS005G011082F04AtanDown) * q11EdgeS005G011082F04AtanP6) / (13 : Rat))) + (q11EdgeS005G011082F04AtanUp - q11EdgeS005G011082F04AtanDown)) = N3.frac (-1217705625022029360074918957449025985315011395967841796671922077455511647888714599724993392773878877580344707351451234357796427492338958622977170617522139304611) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G011082F04AtanSeries.lo = N3.frac (-1217705625050153195387509576765939139141057878052354640515038480488798370863812958742687573275414500498061776384836656649717411743376018099030297520259105156445) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_285cbc04ef3a81d5
  have hBridge53 : q11EdgeS005G011082F04AtanSeries.hi = N3.frac (-1217705625022029360074918957449025985315011395967841796671922077455511647888714599724993392773878877580344707351451234357796427492338958622977170617522139304611) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2d76b175a00fc849
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt56 : (-1217705625050153195387509576765939139141057878052354640515038480488798370863812958742687573275414500498061776384836656649717411743376018099030297520259105156445 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (-1217705625050153195387509576765939139141057878052354640515038480488798370863812958742687573275414500498061776384836656649717411743376018099030297520259105156445 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G011082F04AtanDown * q11EdgeS005G011082F04AtanH0) - (((-q11EdgeS005G011082F04AtanDown) * q11EdgeS005G011082F04AtanP6) / (13 : Rat))) = q11EdgeS005G011082F04AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt60 : (-1217705625022029360074918957449025985315011395967841796671922077455511647888714599724993392773878877580344707351451234357796427492338958622977170617522139304611 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (-1217705625022029360074918957449025985315011395967841796671922077455511647888714599724993392773878877580344707351451234357796427492338958622977170617522139304611 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G011082F04AtanDown * q11EdgeS005G011082F04AtanH0) + (((-q11EdgeS005G011082F04AtanDown) * q11EdgeS005G011082F04AtanP6) / (13 : Rat))) + (q11EdgeS005G011082F04AtanUp - q11EdgeS005G011082F04AtanDown)) = q11EdgeS005G011082F04AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_267664716afe745a : q11EdgeS005G011082F04AtanShifted.lo = N3.frac (3031560156635624862936214206415730973412780243109103760945139213582477063498760844688873645105632018584005287842187455529277455441060434517381649541301962058778261347211878399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G011082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4736d979fce4915a : q11EdgeS005G011082F04AtanShifted.hi = N3.frac (3031560156649035352673932588982674054671705884351816313653525036666487073935931388512829533396402123131166966555082117612765655972239343116333732600911572185245717888690348033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G011082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082F04AtanShifted_exact : atanS q11EdgeS005G011082F04AtanReduced = q11EdgeS005G011082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G011082F04AtanReduced q11EdgeS005G011082F04AtanRatio q11EdgeS005G011082F04AtanIndex q11EdgeS005G011082F04AtanSeries q11EdgeS005G011082F04AtanShifted
    q11EdgeS005G011082F04AtanIndex_exact q11EdgeS005G011082F04AtanRatio_exact q11EdgeS005G011082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G011082F04AtanSeries.lo = N3.frac (-1217705625050153195387509576765939139141057878052354640515038480488798370863812958742687573275414500498061776384836656649717411743376018099030297520259105156445) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_285cbc04ef3a81d5
  have hBridge9 : q11EdgeS005G011082F04AtanSeries.hi = N3.frac (-1217705625022029360074918957449025985315011395967841796671922077455511647888714599724993392773878877580344707351451234357796427492338958622977170617522139304611) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2d76b175a00fc849
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (-1217705625050153195387509576765939139141057878052354640515038480488798370863812958742687573275414500498061776384836656649717411743376018099030297520259105156445 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (3031560156635624862936214206415730973412780243109103760945139213582477063498760844688873645105632018584005287842187455529277455441060434517381649541301962058778261347211878399 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G011082F04AtanSeries.lo) = N3.frac (3031560156635624862936214206415730973412780243109103760945139213582477063498760844688873645105632018584005287842187455529277455441060434517381649541301962058778261347211878399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (-1217705625022029360074918957449025985315011395967841796671922077455511647888714599724993392773878877580344707351451234357796427492338958622977170617522139304611 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (3031560156649035352673932588982674054671705884351816313653525036666487073935931388512829533396402123131166966555082117612765655972239343116333732600911572185245717888690348033 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G011082F04AtanSeries.hi) = N3.frac (3031560156649035352673932588982674054671705884351816313653525036666487073935931388512829533396402123131166966555082117612765655972239343116333732600911572185245717888690348033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G011082F04AtanShifted.lo = N3.frac (3031560156635624862936214206415730973412780243109103760945139213582477063498760844688873645105632018584005287842187455529277455441060434517381649541301962058778261347211878399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_267664716afe745a
  have hBridge21 : q11EdgeS005G011082F04AtanShifted.hi = N3.frac (3031560156649035352673932588982674054671705884351816313653525036666487073935931388512829533396402123131166966555082117612765655972239343116333732600911572185245717888690348033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4736d979fce4915a
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (3031560156635624862936214206415730973412780243109103760945139213582477063498760844688873645105632018584005287842187455529277455441060434517381649541301962058778261347211878399 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (3031560156635624862936214206415730973412780243109103760945139213582477063498760844688873645105632018584005287842187455529277455441060434517381649541301962058778261347211878399 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G011082F04AtanSeries.lo) = q11EdgeS005G011082F04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (3031560156649035352673932588982674054671705884351816313653525036666487073935931388512829533396402123131166966555082117612765655972239343116333732600911572185245717888690348033 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (3031560156649035352673932588982674054671705884351816313653525036666487073935931388512829533396402123131166966555082117612765655972239343116333732600911572185245717888690348033 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G011082F04AtanSeries.hi) = q11EdgeS005G011082F04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G011082F04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_d8b88bb78e06906c : q11EdgeS005G011082F04AtanPositive.lo = N3.frac (20129812821811461577299036038882724402257726929580110244234257290006130080248770264095776414303485228355509859442770976797463559487492752290770039377703371958239201843455664127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G011082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_23e0193188c39757 : q11EdgeS005G011082F04AtanPositive.hi = N3.frac (20129812821824872067110479361416008338784024635769622398848442433572145017407078237757677476023779615565029988810075815260382605361934632589027218097867685849750250147565854721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G011082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082F04AtanPositive_exact : atanP q11EdgeS005G011082F04AtanMagnitude = q11EdgeS005G011082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G011082F04AtanMagnitude q11EdgeS005G011082F04AtanReduced q11EdgeS005G011082F04AtanShifted q11EdgeS005G011082F04AtanPositive
    q11EdgeS005G011082F04AtanReduced_exact q11EdgeS005G011082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G011082F04AtanMagnitude = N3.frac (4078189638573896652349) (850490831612500000000) := by simp only [q11EdgeS005G011082F04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (850490831612500000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 850490831612500000000 < (4078189638573896652349 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G011082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G011082F04AtanShifted.lo = N3.frac (3031560156635624862936214206415730973412780243109103760945139213582477063498760844688873645105632018584005287842187455529277455441060434517381649541301962058778261347211878399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_267664716afe745a
  have hBridge24 : q11EdgeS005G011082F04AtanShifted.hi = N3.frac (3031560156649035352673932588982674054671705884351816313653525036666487073935931388512829533396402123131166966555082117612765655972239343116333732600911572185245717888690348033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4736d979fce4915a
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (3031560156649035352673932588982674054671705884351816313653525036666487073935931388512829533396402123131166966555082117612765655972239343116333732600911572185245717888690348033 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (20129812821811461577299036038882724402257726929580110244234257290006130080248770264095776414303485228355509859442770976797463559487492752290770039377703371958239201843455664127 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G011082F04AtanShifted.hi) = N3.frac (20129812821811461577299036038882724402257726929580110244234257290006130080248770264095776414303485228355509859442770976797463559487492752290770039377703371958239201843455664127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (3031560156635624862936214206415730973412780243109103760945139213582477063498760844688873645105632018584005287842187455529277455441060434517381649541301962058778261347211878399 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (20129812821824872067110479361416008338784024635769622398848442433572145017407078237757677476023779615565029988810075815260382605361934632589027218097867685849750250147565854721 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G011082F04AtanShifted.lo) = N3.frac (20129812821824872067110479361416008338784024635769622398848442433572145017407078237757677476023779615565029988810075815260382605361934632589027218097867685849750250147565854721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G011082F04AtanPositive.lo = N3.frac (20129812821811461577299036038882724402257726929580110244234257290006130080248770264095776414303485228355509859442770976797463559487492752290770039377703371958239201843455664127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d8b88bb78e06906c
  have hBridge46 : q11EdgeS005G011082F04AtanPositive.hi = N3.frac (20129812821824872067110479361416008338784024635769622398848442433572145017407078237757677476023779615565029988810075815260382605361934632589027218097867685849750250147565854721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_23e0193188c39757
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (20129812821811461577299036038882724402257726929580110244234257290006130080248770264095776414303485228355509859442770976797463559487492752290770039377703371958239201843455664127 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (20129812821811461577299036038882724402257726929580110244234257290006130080248770264095776414303485228355509859442770976797463559487492752290770039377703371958239201843455664127 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G011082F04AtanShifted.hi) = q11EdgeS005G011082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (20129812821824872067110479361416008338784024635769622398848442433572145017407078237757677476023779615565029988810075815260382605361934632589027218097867685849750250147565854721 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (20129812821824872067110479361416008338784024635769622398848442433572145017407078237757677476023779615565029988810075815260382605361934632589027218097867685849750250147565854721 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G011082F04AtanShifted.lo) = q11EdgeS005G011082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G011082F04AtanValue_exact : atanI q11EdgeS005G011082F04AtanArgument = q11EdgeS005G011082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G011082F04AtanArgument q11EdgeS005G011082F04AtanMagnitude q11EdgeS005G011082F04AtanPositive q11EdgeS005G011082F04AtanValue
    q11EdgeS005G011082F04AtanMagnitude_exact q11EdgeS005G011082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G011082F04AtanArgument = N3.frac (4078189638573896652349) (850490831612500000000) := by simp only [q11EdgeS005G011082F04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (850490831612500000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 850490831612500000000 ≤ (4078189638573896652349 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G011082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G011082F04AtanPositive.lo = N3.frac (20129812821811461577299036038882724402257726929580110244234257290006130080248770264095776414303485228355509859442770976797463559487492752290770039377703371958239201843455664127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d8b88bb78e06906c
  have hBridge10 : q11EdgeS005G011082F04AtanPositive.hi = N3.frac (20129812821824872067110479361416008338784024635769622398848442433572145017407078237757677476023779615565029988810075815260382605361934632589027218097867685849750250147565854721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_23e0193188c39757
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1501049934570 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (20129812821811461577299036038882724402257726929580110244234257290006130080248770264095776414303485228355509859442770976797463559487492752290770039377703371958239201843455664127 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 5492195548407975779764941571566483203546315395344412751920925625777500786344982719579825441771737905403509105413574611490361099343705157443108979388060073672957197164899991552 rfl
  have hInt13 : (20129812821811461577299036038882724402257726929580110244234257290006130080248770264095776414303485228355509859442770976797463559487492752290770039377703371958239201843455664127 : Int) * 1099511627776 < ((1501049934570 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 9252792444860195273709471417793437177613548701056572592306560341811533899559873812891864689110297370482659963239019728370658032767235595565609373138284118327042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS005G011082F04AtanPositive.lo) = N3.frac (1501049934570) 1099511627776 := root129_rdn_cert (1501049934570 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1501049934572 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (20129812821824872067110479361416008338784024635769622398848442433572145017407078237757677476023779615565029988810075815260382605361934632589027218097867685849750250147565854721 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 5492197036993315596827329571029216785591950758123123869798776526650014023357098033851659805545614434000783969125834217549751089475659354919603787903237670813317128443444330495 rfl
  have hInt17 : (20129812821824872067110479361416008338784024635769622398848442433572145017407078237757677476023779615565029988810075815260382605361934632589027218097867685849750250147565854721 : Int) * 1099511627776 ≤ (1501049934572 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 9252790956274855456647083418330703595567913338277861474428709440939020662547758498620030325336420841885385099526760122311268042635281398089114564623106521186682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS005G011082F04AtanPositive.hi) = N3.frac (1501049934572) 1099511627776 := root129_rup_cert (1501049934572 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G011082F04AtanValue.lo = N3.frac (750524967285) (549755813888) := by simp only [q11EdgeS005G011082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G011082F04AtanValue.hi = N3.frac (375262483643) (274877906944) := by simp only [q11EdgeS005G011082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1501049934570 : Int) * 549755813888 = (750524967285 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G011082F04AtanPositive.lo) = q11EdgeS005G011082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1501049934572 : Int) * 274877906944 = (375262483643 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G011082F04AtanPositive.hi) = q11EdgeS005G011082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G011082F04 : EV := ⟨⟨((2956570148471 : Rat) / 549755813888), ((2956570148475 : Rat) / 549755813888)⟩, ⟨((1879564335189 : Rat) / 1099511627776), ((939782167595 : Rat) / 549755813888)⟩, ⟨((750524967285 : Rat) / 549755813888), ((375262483643 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS005G011082F04AtU_exact : edge q11EdgeS005G011082F04U q11EdgeS005G011082Y = q11EdgeS005G011082F04 := by
  refine q11Edge082_exact q11EdgeS005G011082F04U q11EdgeS005G011082Y q11EdgeS005G011082F04LogArgument q11EdgeS005G011082F04AtanArgument q11EdgeS005G011082F04LogValue q11EdgeS005G011082F04AtanValue q11EdgeS005G011082F04
    q11EdgeS005G011082F04LogArgument_exact q11EdgeS005G011082F04AtanArgument_exact q11EdgeS005G011082F04LogValue_exact q11EdgeS005G011082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G011082F04U = N3.frac (4078189638573896652349) (753885727751597005000) := by simp only [q11EdgeS005G011082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 753885727751597005000 ≤ (4078189638573896652349 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G011082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (150777145550319401 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 150777145550319401 ≤ (170098166322500000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G011082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G011082F04LogValue.lo = N3.frac (1879564335189) (549755813888) := by simp only [q11EdgeS005G011082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G011082F04LogValue.hi = N3.frac (939782167595) (274877906944) := by simp only [q11EdgeS005G011082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (1879564335189 : Int) * (1099511627776 : Int) = (1879564335189 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082F04LogValue.lo) = N3.frac (1879564335189) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (939782167595 : Int) * (549755813888 : Int) = (939782167595 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082F04LogValue.hi) = N3.frac (939782167595) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G011082F04AtanValue.lo = N3.frac (750524967285) (549755813888) := by simp only [q11EdgeS005G011082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G011082F04AtanValue.hi = N3.frac (375262483643) (274877906944) := by simp only [q11EdgeS005G011082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((1879564335189 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (780052707413 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082F04LogValue.lo) - (1 : Rat)) = N3.frac (780052707413) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (753885727751597005000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (828906123677252799551116410880000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (4078189638573896652349 : Int) * (780052707413 : Int) * (828906123677252799551116410880000 : Int) = (3181202868913212023934094676163137 : Int) * 753885727751597005000 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G011082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082F04LogValue.lo) - (1 : Rat))) = N3.frac (3181202868913212023934094676163137) (828906123677252799551116410880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (150777145550319401 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (2590331636491414998597238784 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (170098166322500000 : Int) * (750524967285 : Int) * (2590331636491414998597238784 : Int) = (3989466272326025039356640625 : Int) * 150777145550319401 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G011082Y * q11EdgeS005G011082F04AtanValue.lo) = N3.frac (3989466272326025039356640625) (2590331636491414998597238784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (828906123677252799551116410880000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2590331636491414998597238784 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (828906123677252799551116410880000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((3181202868913212023934094676163137 : Int) * 2590331636491414998597238784 + (3989466272326025039356640625 : Int) * 828906123677252799551116410880000) * (828906123677252799551116410880000 : Int) = (4457832076057540036528219676163137 : Int) * 828906123677252799551116410880000 * 2590331636491414998597238784 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G011082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G011082Y * q11EdgeS005G011082F04AtanValue.lo)) = N3.frac (4457832076057540036528219676163137) (828906123677252799551116410880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((939782167595 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (390026353707 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082F04LogValue.hi) - (1 : Rat)) = N3.frac (390026353707) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (753885727751597005000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (414453061838626399775558205440000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (4078189638573896652349 : Int) * (390026353707 : Int) * (414453061838626399775558205440000 : Int) = (1590601434458645106786334286407743 : Int) * 753885727751597005000 * 549755813888 := by decide +kernel
  have hBridge67 : (q11EdgeS005G011082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082F04LogValue.hi) - (1 : Rat))) = N3.frac (1590601434458645106786334286407743) (414453061838626399775558205440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (150777145550319401 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (1295165818245707499298619392 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (170098166322500000 : Int) * (375262483643 : Int) * (1295165818245707499298619392 : Int) = (1994733136165670303527109375 : Int) * 150777145550319401 * 274877906944 := by decide +kernel
  have hBridge72 : (q11EdgeS005G011082Y * q11EdgeS005G011082F04AtanValue.hi) = N3.frac (1994733136165670303527109375) (1295165818245707499298619392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (414453061838626399775558205440000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1295165818245707499298619392 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (414453061838626399775558205440000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((1590601434458645106786334286407743 : Int) * 1295165818245707499298619392 + (1994733136165670303527109375 : Int) * 414453061838626399775558205440000) * (414453061838626399775558205440000 : Int) = (2228916038031659603915009286407743 : Int) * 414453061838626399775558205440000 * 1295165818245707499298619392 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G011082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G011082Y * q11EdgeS005G011082F04AtanValue.hi)) = N3.frac (2228916038031659603915009286407743) (414453061838626399775558205440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (828906123677252799551116410880000 : Nat) := by decide +kernel
  have hInt79 : (5913140296942 : Int) * 828906123677252799551116410880000 ≤ (4457832076057540036528219676163137 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (4457832076057540036528219676163137 : Int) * 1099511627776 < ((5913140296942 : Int)+1) * 828906123677252799551116410880000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G011082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G011082Y * q11EdgeS005G011082F04AtanValue.lo))) = N3.frac (5913140296942) 1099511627776 := root129_rdn_cert (5913140296942 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (414453061838626399775558205440000 : Nat) := by decide +kernel
  have hInt83 : ((5913140296950 : Int)-1) * 414453061838626399775558205440000 < (2228916038031659603915009286407743 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (2228916038031659603915009286407743 : Int) * 1099511627776 ≤ (5913140296950 : Int) * 414453061838626399775558205440000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G011082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G011082Y * q11EdgeS005G011082F04AtanValue.hi))) = N3.frac (5913140296950) 1099511627776 := root129_rup_cert (5913140296950 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G011082F04.g.lo = N3.frac (2956570148471) (549755813888) := by simp only [q11EdgeS005G011082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (5913140296942 : Int) * 549755813888 = (2956570148471 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G011082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G011082Y * q11EdgeS005G011082F04AtanValue.lo))) = q11EdgeS005G011082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G011082F04.g.hi = N3.frac (2956570148475) (549755813888) := by simp only [q11EdgeS005G011082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (5913140296950 : Int) * 549755813888 = (2956570148475 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G011082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G011082Y * q11EdgeS005G011082F04AtanValue.hi))) = q11EdgeS005G011082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G011082F04.l.lo = N3.frac (1879564335189) (1099511627776) := by simp only [q11EdgeS005G011082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1879564335189 : Int) * 1099511627776 = (1879564335189 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082F04LogValue.lo) = q11EdgeS005G011082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G011082F04.l.hi = N3.frac (939782167595) (549755813888) := by simp only [q11EdgeS005G011082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (939782167595 : Int) * 549755813888 = (939782167595 : Int) * 549755813888 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082F04LogValue.hi) = q11EdgeS005G011082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G011082F04.a.lo = N3.frac (750524967285) (549755813888) := by simp only [q11EdgeS005G011082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (750524967285 : Int) * 549755813888 = (750524967285 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G011082F04AtanValue.lo = q11EdgeS005G011082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G011082F04.a.hi = N3.frac (375262483643) (274877906944) := by simp only [q11EdgeS005G011082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (375262483643 : Int) * 274877906944 = (375262483643 : Int) * 274877906944 := by decide +kernel
  have hBridge115 : q11EdgeS005G011082F04AtanValue.hi = q11EdgeS005G011082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G011082F04_exact : edge (q11EdgeS005G011082X + frequencyEdge 4) q11EdgeS005G011082Y = q11EdgeS005G011082F04 := by
  rw [q11EdgeS005G011082F04U_exact]
  exact q11EdgeS005G011082F04AtU_exact

end Li2Lean.P0.Q11Data
end
