/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G032.Coordinates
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

def q11EdgeS005G032082F03U : Rat := ((20507976727887083321181 : Rat) / 5969507650572297845000)
def q11EdgeS005G032082F03LogArgument : Rat := ((426628284485631438166959445127891513203234761 : Rat) / 35635021590241195227939553323391644025000000)
def q11EdgeS005G032082F03AtanArgument : Rat := ((6835992242629027773727 : Rat) / 819971206410000000000)
theorem q11EdgeS005G032082F03U_exact : q11EdgeS005G032082X + frequencyEdge 3 = q11EdgeS005G032082F03U := by
  have hBridge1 : q11EdgeS005G032082X = N3.frac (-385300049115959136319) (5969507650572297845000) := by simp only [q11EdgeS005G032082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5969507650572297845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (5969507650572297845000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-385300049115959136319 : Int) * 2 + (7 : Int) * 5969507650572297845000) * (5969507650572297845000 : Int) = (20507976727887083321181 : Int) * 5969507650572297845000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G032082X + frequencyEdge 3) = N3.frac (20507976727887083321181) (5969507650572297845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G032082F03U = N3.frac (20507976727887083321181) (5969507650572297845000) := by simp only [q11EdgeS005G032082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (5969507650572297845000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (5969507650572297845000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (20507976727887083321181 : Int) * 5969507650572297845000 = (20507976727887083321181 : Int) * 5969507650572297845000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G032082X + frequencyEdge 3) = q11EdgeS005G032082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G032082F03LogArgument_exact : q11EdgeS005G032082F03U ^ 2 + q11EdgeS005G032082Y ^ 2 = q11EdgeS005G032082F03LogArgument := by
  have hBridge1 : q11EdgeS005G032082F03U = N3.frac (20507976727887083321181) (5969507650572297845000) := by simp only [q11EdgeS005G032082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (5969507650572297845000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (5969507650572297845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (35635021590241195227939553323391644025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (20507976727887083321181 : Int) * (20507976727887083321181 : Int) * (35635021590241195227939553323391644025000000 : Int) = (420577109471558200741166545127891513203234761 : Int) * 5969507650572297845000 * 5969507650572297845000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G032082F03U * q11EdgeS005G032082F03U) = N3.frac (420577109471558200741166545127891513203234761) (35635021590241195227939553323391644025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082F03U ^ 2) = (q11EdgeS005G032082F03U * q11EdgeS005G032082F03U) := pow_two q11EdgeS005G032082F03U
  have hBridge8 : (q11EdgeS005G032082F03U ^ 2) = N3.frac (420577109471558200741166545127891513203234761) (35635021590241195227939553323391644025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082Y = N3.frac (2148396174000000) (5213543799626461) := by simp only [q11EdgeS005G032082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (5213543799626461 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (5213543799626461 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (27181038950623516125123131384521 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2148396174000000 : Int) * (2148396174000000 : Int) * (27181038950623516125123131384521 : Int) = (4615606120457838276000000000000 : Int) * 5213543799626461 * 5213543799626461 := by decide +kernel
  have hBridge14 : (q11EdgeS005G032082Y * q11EdgeS005G032082Y) = N3.frac (4615606120457838276000000000000) (27181038950623516125123131384521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G032082Y ^ 2) = (q11EdgeS005G032082Y * q11EdgeS005G032082Y) := pow_two q11EdgeS005G032082Y
  have hBridge16 : (q11EdgeS005G032082Y ^ 2) = N3.frac (4615606120457838276000000000000) (27181038950623516125123131384521) := hBridge15.trans hBridge14
  have hInt17 : (35635021590241195227939553323391644025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (27181038950623516125123131384521 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (35635021590241195227939553323391644025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((420577109471558200741166545127891513203234761 : Int) * 27181038950623516125123131384521 + (4615606120457838276000000000000 : Int) * 35635021590241195227939553323391644025000000) * (35635021590241195227939553323391644025000000 : Int) = (426628284485631438166959445127891513203234761 : Int) * 35635021590241195227939553323391644025000000 * 27181038950623516125123131384521 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G032082F03U ^ 2) + (q11EdgeS005G032082Y ^ 2)) = N3.frac (426628284485631438166959445127891513203234761) (35635021590241195227939553323391644025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G032082F03LogArgument = N3.frac (426628284485631438166959445127891513203234761) (35635021590241195227939553323391644025000000) := by simp only [q11EdgeS005G032082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (35635021590241195227939553323391644025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (35635021590241195227939553323391644025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (426628284485631438166959445127891513203234761 : Int) * 35635021590241195227939553323391644025000000 = (426628284485631438166959445127891513203234761 : Int) * 35635021590241195227939553323391644025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G032082F03U ^ 2) + (q11EdgeS005G032082Y ^ 2)) = q11EdgeS005G032082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G032082F03AtanArgument_exact : q11EdgeS005G032082F03U / q11EdgeS005G032082Y = q11EdgeS005G032082F03AtanArgument := by
  have hBridge1 : q11EdgeS005G032082F03U = N3.frac (20507976727887083321181) (5969507650572297845000) := by simp only [q11EdgeS005G032082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G032082Y = N3.frac (2148396174000000) (5213543799626461) := by simp only [q11EdgeS005G032082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5969507650572297845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5213543799626461 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (819971206410000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (2148396174000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (20507976727887083321181 : Int) * 5213543799626461 * (819971206410000000000 : Int) = (6835992242629027773727 : Int) * 5969507650572297845000 * (2148396174000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G032082F03U / q11EdgeS005G032082Y) = N3.frac (6835992242629027773727) (819971206410000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G032082F03AtanArgument = N3.frac (6835992242629027773727) (819971206410000000000) := by simp only [q11EdgeS005G032082F03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (819971206410000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (819971206410000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6835992242629027773727 : Int) * 819971206410000000000 = (6835992242629027773727 : Int) * 819971206410000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G032082F03U / q11EdgeS005G032082Y) = q11EdgeS005G032082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G032082F03LogK : Int := 4
def q11EdgeS005G032082F03LogDown : Rat := ((411360385967 : Rat) / 549755813888)
def q11EdgeS005G032082F03LogUp : Rat := ((822720771935 : Rat) / 1099511627776)
def q11EdgeS005G032082F03LogY : Rat := ((-138395427921 : Rat) / 961116199855)
theorem q11EdgeS005G032082F03LogK_exact : logRed q11EdgeS005G032082F03LogArgument = q11EdgeS005G032082F03LogK := by
  have hBridge1 : q11EdgeS005G032082F03LogArgument = N3.frac (426628284485631438166959445127891513203234761) (35635021590241195227939553323391644025000000) := by simp only [q11EdgeS005G032082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (35635021590241195227939553323391644025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-12656847419418463476827303226367487863993159 : Int) * 426628284485631438166959445127891513203234761 + (151529839483011299385428969702255790678146767 : Int) * 35635021590241195227939553323391644025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G032082F03LogArgument.num = (426628284485631438166959445127891513203234761 : Int) ∧ q11EdgeS005G032082F03LogArgument.den = (35635021590241195227939553323391644025000000 : Nat) := N3.canonical hInt2 (-12656847419418463476827303226367487863993159) (151529839483011299385428969702255790678146767) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 426628284485631438166959445127891513203234761 := by decide +kernel
  have hInt6 : (426628284485631438166959445127891513203234761 : Nat) < 2 ^ (148 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 426628284485631438166959445127891513203234761 = 148 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 35635021590241195227939553323391644025000000 := by decide +kernel
  have hInt9 : (35635021590241195227939553323391644025000000 : Nat) < 2 ^ (144 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 35635021590241195227939553323391644025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (35635021590241195227939553323391644025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (570160345443859123647032853174266304400000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (426628284485631438166959445127891513203234761 : Int) * 1 * (570160345443859123647032853174266304400000000 : Int) = (426628284485631438166959445127891513203234761 : Int) * 35635021590241195227939553323391644025000000 * (16 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G032082F03LogArgument / pow2z (4 : Int)) = N3.frac (426628284485631438166959445127891513203234761) (570160345443859123647032853174266304400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (570160345443859123647032853174266304400000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (426628284485631438166959445127891513203234761 : Int) * 3 ≤ (4 : Int) * 570160345443859123647032853174266304400000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G032082F03LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (570160345443859123647032853174266304400000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 570160345443859123647032853174266304400000000 ≤ (426628284485631438166959445127891513203234761 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G032082F03LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (148 : Int) - 144 = 4 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G032082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G032082F03LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 426628284485631438166959445127891513203234761 : Int) - (Nat.log2 35635021590241195227939553323391644025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G032082F03LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS005G032082F03LogDown_exact : rdn (q11EdgeS005G032082F03LogArgument / pow2z q11EdgeS005G032082F03LogK) = q11EdgeS005G032082F03LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G032082F03LogK = pow2z (4 : Int) := by simp only [q11EdgeS005G032082F03LogK]
  have hBridge8 : pow2z q11EdgeS005G032082F03LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082F03LogArgument = N3.frac (426628284485631438166959445127891513203234761) (35635021590241195227939553323391644025000000) := by simp only [q11EdgeS005G032082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (35635021590241195227939553323391644025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (570160345443859123647032853174266304400000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (426628284485631438166959445127891513203234761 : Int) * 1 * (570160345443859123647032853174266304400000000 : Int) = (426628284485631438166959445127891513203234761 : Int) * 35635021590241195227939553323391644025000000 * (16 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G032082F03LogArgument / pow2z q11EdgeS005G032082F03LogK) = N3.frac (426628284485631438166959445127891513203234761) (570160345443859123647032853174266304400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (570160345443859123647032853174266304400000000 : Nat) := by decide +kernel
  have hInt17 : (822720771934 : Int) * 570160345443859123647032853174266304400000000 ≤ (426628284485631438166959445127891513203234761 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (426628284485631438166959445127891513203234761 : Int) * 1099511627776 < ((822720771934 : Int)+1) * 570160345443859123647032853174266304400000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G032082F03LogArgument / pow2z q11EdgeS005G032082F03LogK)) = N3.frac (822720771934) 1099511627776 := root129_rdn_cert (822720771934 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G032082F03LogDown = N3.frac (411360385967) (549755813888) := by simp only [q11EdgeS005G032082F03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (822720771934 : Int) * 549755813888 = (411360385967 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G032082F03LogArgument / pow2z q11EdgeS005G032082F03LogK)) = q11EdgeS005G032082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G032082F03LogUp_exact : rup (q11EdgeS005G032082F03LogArgument / pow2z q11EdgeS005G032082F03LogK) = q11EdgeS005G032082F03LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G032082F03LogK = pow2z (4 : Int) := by simp only [q11EdgeS005G032082F03LogK]
  have hBridge8 : pow2z q11EdgeS005G032082F03LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082F03LogArgument = N3.frac (426628284485631438166959445127891513203234761) (35635021590241195227939553323391644025000000) := by simp only [q11EdgeS005G032082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (35635021590241195227939553323391644025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (570160345443859123647032853174266304400000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (426628284485631438166959445127891513203234761 : Int) * 1 * (570160345443859123647032853174266304400000000 : Int) = (426628284485631438166959445127891513203234761 : Int) * 35635021590241195227939553323391644025000000 * (16 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G032082F03LogArgument / pow2z q11EdgeS005G032082F03LogK) = N3.frac (426628284485631438166959445127891513203234761) (570160345443859123647032853174266304400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (570160345443859123647032853174266304400000000 : Nat) := by decide +kernel
  have hInt17 : ((822720771935 : Int)-1) * 570160345443859123647032853174266304400000000 < (426628284485631438166959445127891513203234761 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (426628284485631438166959445127891513203234761 : Int) * 1099511627776 ≤ (822720771935 : Int) * 570160345443859123647032853174266304400000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G032082F03LogArgument / pow2z q11EdgeS005G032082F03LogK)) = N3.frac (822720771935) 1099511627776 := root129_rup_cert (822720771935 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G032082F03LogUp = N3.frac (822720771935) (1099511627776) := by simp only [q11EdgeS005G032082F03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (822720771935 : Int) * 1099511627776 = (822720771935 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G032082F03LogArgument / pow2z q11EdgeS005G032082F03LogK)) = q11EdgeS005G032082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G032082F03LogY_exact : logCoordinate q11EdgeS005G032082F03LogDown = q11EdgeS005G032082F03LogY := by
  have hBridge1 : q11EdgeS005G032082F03LogDown = N3.frac (411360385967) (549755813888) := by simp only [q11EdgeS005G032082F03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((411360385967 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-138395427921 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G032082F03LogDown - (1 : Rat)) = N3.frac (-138395427921) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((411360385967 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (961116199855 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G032082F03LogDown + (1 : Rat)) = N3.frac (961116199855) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (961116199855 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (961116199855 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-138395427921 : Int) * 549755813888 * (961116199855 : Int) = (-138395427921 : Int) * 549755813888 * (961116199855 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G032082F03LogDown - (1 : Rat)) / (q11EdgeS005G032082F03LogDown + (1 : Rat))) = N3.frac (-138395427921) (961116199855) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G032082F03LogDown = ((q11EdgeS005G032082F03LogDown - (1 : Rat)) / (q11EdgeS005G032082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G032082F03LogDown = N3.frac (-138395427921) (961116199855) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G032082F03LogY = N3.frac (-138395427921) (961116199855) := by simp only [q11EdgeS005G032082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (961116199855 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (961116199855 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-138395427921 : Int) * 961116199855 = (-138395427921 : Int) * 961116199855 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G032082F03LogDown = q11EdgeS005G032082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G032082F03LogH0 : Rat := ((7450417158546044946767532927628355052769553740469850446507048774080354737230464010768443773653130886069848962729723356676 : Rat) / 7398635972670287486884476211038027481153412874957383474764387784990739378441249724160376325240171874067402877951279296875)
def q11EdgeS005G032082F03LogH1 : Rat := ((8110539827764732057123236117914128470420995969389691060776159182068379770271814957665519837077483 : Rat) / 24028193435827001207033683690253605180495305373649429469321602492938386056770076343806792075390625)
def q11EdgeS005G032082F03LogH2 : Rat := ((1760219649310508110692898770138319392457444109215639975802558175612222496 : Rat) / 8670578407548507379219043800843806166993971474411471018517421264008296875)
def q11EdgeS005G032082F03LogH3 : Rat := ((1362897011919346637475207662345575613574443777681 : Rat) / 9386339858079168821443422984104557219494962556875)
def q11EdgeS005G032082F03LogH4 : Rat := ((10333567496085809679671444 : Rat) / 91450690612747913900081475)
def q11EdgeS005G032082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G032082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G032082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G032082F03LogP1 : Rat := ((19153294469436706382241 : Rat) / 923744349623716302021025)
def q11EdgeS005G032082F03LogP2 : Rat := ((366848689032954723832297802714348022400182081 : Rat) / 853303623461742620131220271282232474499542050625)
def q11EdgeS005G032082F03LogP3 : Rat := ((7026360966774997834522007258561129200992012031415606335133184823521 : Rat) / 788234400686227943565367618258527833363088315855588274410674660364390625)
def q11EdgeS005G032082F03LogP4 : Rat := ((134577960645197515469557023389541443791138466363006991581566843939222964164533261953490561 : Rat) / 728127073812939430516172233037988035772585011322709983918836439179951092629396252842630062890625)
def q11EdgeS005G032082F03LogP5 : Rat := ((2577611309333732298778344355138599647866386042197688289327635646702680570969354430101280605155026740296251527201 : Rat) / 672603270242753407898588746458002498286673897723398497705853434999158125312840884014579665930924715824309352541025390625)
def q11EdgeS005G032082F03LogP6 : Rat := ((49369748435419282223040539782558975631172881383398389699604326378603373721034816227264571948181563116761724700082107408286319914837441 : Rat) / 621313470425176943189871601244832827980865939960198409225313223363795979661108471248867408890686553492374929908157798476470092190905527587890625)
theorem q11EdgeS005G032082F03LogH6_exact : hsum (q11EdgeS005G032082F03LogY ^ 2) 6 0 = q11EdgeS005G032082F03LogH6 := by
  have hBridge1 : q11EdgeS005G032082F03LogY = N3.frac (-138395427921) (961116199855) := by simp only [q11EdgeS005G032082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (961116199855 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (961116199855 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (923744349623716302021025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-138395427921 : Int) * (-138395427921 : Int) * (923744349623716302021025 : Int) = (19153294469436706382241 : Int) * 961116199855 * 961116199855 := by decide +kernel
  have hBridge6 : (q11EdgeS005G032082F03LogY * q11EdgeS005G032082F03LogY) = N3.frac (19153294469436706382241) (923744349623716302021025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082F03LogY ^ 2) = (q11EdgeS005G032082F03LogY * q11EdgeS005G032082F03LogY) := pow_two q11EdgeS005G032082F03LogY
  have hBridge8 : (q11EdgeS005G032082F03LogY ^ 2) = N3.frac (19153294469436706382241) (923744349623716302021025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082F03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G032082F03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G032082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G032082F03LogH5_exact : hsum (q11EdgeS005G032082F03LogY ^ 2) 5 1 = q11EdgeS005G032082F03LogH5 := by
  have hBridge1 : q11EdgeS005G032082F03LogY = N3.frac (-138395427921) (961116199855) := by simp only [q11EdgeS005G032082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (961116199855 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (961116199855 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (923744349623716302021025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-138395427921 : Int) * (-138395427921 : Int) * (923744349623716302021025 : Int) = (19153294469436706382241 : Int) * 961116199855 * 961116199855 := by decide +kernel
  have hBridge6 : (q11EdgeS005G032082F03LogY * q11EdgeS005G032082F03LogY) = N3.frac (19153294469436706382241) (923744349623716302021025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082F03LogY ^ 2) = (q11EdgeS005G032082F03LogY * q11EdgeS005G032082F03LogY) := pow_two q11EdgeS005G032082F03LogY
  have hBridge8 : (q11EdgeS005G032082F03LogY ^ 2) = N3.frac (19153294469436706382241) (923744349623716302021025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082F03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G032082F03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G032082F03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G032082F03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (923744349623716302021025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (19153294469436706382241 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 923744349623716302021025 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G032082F03LogY ^ 2) * q11EdgeS005G032082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G032082F03LogY ^ 2) * q11EdgeS005G032082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G032082F03LogY ^ 2) * q11EdgeS005G032082F03LogH6)) = q11EdgeS005G032082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G032082F03LogY ^ 2) 5 0 q11EdgeS005G032082F03LogH6 q11EdgeS005G032082F03LogH5 q11EdgeS005G032082F03LogH6_exact hBridge32
theorem q11EdgeS005G032082F03LogH4_exact : hsum (q11EdgeS005G032082F03LogY ^ 2) 4 2 = q11EdgeS005G032082F03LogH4 := by
  have hBridge1 : q11EdgeS005G032082F03LogY = N3.frac (-138395427921) (961116199855) := by simp only [q11EdgeS005G032082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (961116199855 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (961116199855 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (923744349623716302021025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-138395427921 : Int) * (-138395427921 : Int) * (923744349623716302021025 : Int) = (19153294469436706382241 : Int) * 961116199855 * 961116199855 := by decide +kernel
  have hBridge6 : (q11EdgeS005G032082F03LogY * q11EdgeS005G032082F03LogY) = N3.frac (19153294469436706382241) (923744349623716302021025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082F03LogY ^ 2) = (q11EdgeS005G032082F03LogY * q11EdgeS005G032082F03LogY) := pow_two q11EdgeS005G032082F03LogY
  have hBridge8 : (q11EdgeS005G032082F03LogY ^ 2) = N3.frac (19153294469436706382241) (923744349623716302021025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082F03LogH4 = N3.frac (10333567496085809679671444) (91450690612747913900081475) := by simp only [q11EdgeS005G032082F03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G032082F03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G032082F03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (923744349623716302021025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (10161187845860879322231275 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (19153294469436706382241 : Int) * (1 : Int) * (10161187845860879322231275 : Int) = (19153294469436706382241 : Int) * 923744349623716302021025 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G032082F03LogY ^ 2) * q11EdgeS005G032082F03LogH5) = N3.frac (19153294469436706382241) (10161187845860879322231275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (10161187845860879322231275 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (91450690612747913900081475 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 10161187845860879322231275 + (19153294469436706382241 : Int) * 9) * (91450690612747913900081475 : Int) = (10333567496085809679671444 : Int) * 9 * 10161187845860879322231275 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G032082F03LogY ^ 2) * q11EdgeS005G032082F03LogH5)) = N3.frac (10333567496085809679671444) (91450690612747913900081475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (91450690612747913900081475 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (91450690612747913900081475 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (10333567496085809679671444 : Int) * 91450690612747913900081475 = (10333567496085809679671444 : Int) * 91450690612747913900081475 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G032082F03LogY ^ 2) * q11EdgeS005G032082F03LogH5)) = q11EdgeS005G032082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G032082F03LogY ^ 2) 4 1 q11EdgeS005G032082F03LogH5 q11EdgeS005G032082F03LogH4 q11EdgeS005G032082F03LogH5_exact hBridge32
theorem q11EdgeS005G032082F03LogH3_exact : hsum (q11EdgeS005G032082F03LogY ^ 2) 3 3 = q11EdgeS005G032082F03LogH3 := by
  have hBridge1 : q11EdgeS005G032082F03LogY = N3.frac (-138395427921) (961116199855) := by simp only [q11EdgeS005G032082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (961116199855 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (961116199855 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (923744349623716302021025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-138395427921 : Int) * (-138395427921 : Int) * (923744349623716302021025 : Int) = (19153294469436706382241 : Int) * 961116199855 * 961116199855 := by decide +kernel
  have hBridge6 : (q11EdgeS005G032082F03LogY * q11EdgeS005G032082F03LogY) = N3.frac (19153294469436706382241) (923744349623716302021025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082F03LogY ^ 2) = (q11EdgeS005G032082F03LogY * q11EdgeS005G032082F03LogY) := pow_two q11EdgeS005G032082F03LogY
  have hBridge8 : (q11EdgeS005G032082F03LogY ^ 2) = N3.frac (19153294469436706382241) (923744349623716302021025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082F03LogH3 = N3.frac (1362897011919346637475207662345575613574443777681) (9386339858079168821443422984104557219494962556875) := by simp only [q11EdgeS005G032082F03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G032082F03LogH4 = N3.frac (10333567496085809679671444) (91450690612747913900081475) := by simp only [q11EdgeS005G032082F03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (923744349623716302021025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (91450690612747913900081475 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9386339858079168821443422984104557219494962556875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (19153294469436706382241 : Int) * (10333567496085809679671444 : Int) * (9386339858079168821443422984104557219494962556875 : Int) = (21991317908036805840432950330638867932306269556 : Int) * 923744349623716302021025 * 91450690612747913900081475 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G032082F03LogY ^ 2) * q11EdgeS005G032082F03LogH4) = N3.frac (21991317908036805840432950330638867932306269556) (9386339858079168821443422984104557219494962556875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (9386339858079168821443422984104557219494962556875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (9386339858079168821443422984104557219494962556875 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 9386339858079168821443422984104557219494962556875 + (21991317908036805840432950330638867932306269556 : Int) * 7) * (9386339858079168821443422984104557219494962556875 : Int) = (1362897011919346637475207662345575613574443777681 : Int) * 7 * 9386339858079168821443422984104557219494962556875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G032082F03LogY ^ 2) * q11EdgeS005G032082F03LogH4)) = N3.frac (1362897011919346637475207662345575613574443777681) (9386339858079168821443422984104557219494962556875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9386339858079168821443422984104557219494962556875 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (9386339858079168821443422984104557219494962556875 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1362897011919346637475207662345575613574443777681 : Int) * 9386339858079168821443422984104557219494962556875 = (1362897011919346637475207662345575613574443777681 : Int) * 9386339858079168821443422984104557219494962556875 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G032082F03LogY ^ 2) * q11EdgeS005G032082F03LogH4)) = q11EdgeS005G032082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G032082F03LogY ^ 2) 3 2 q11EdgeS005G032082F03LogH4 q11EdgeS005G032082F03LogH3 q11EdgeS005G032082F03LogH4_exact hBridge32
theorem q11EdgeS005G032082F03LogH2_exact : hsum (q11EdgeS005G032082F03LogY ^ 2) 2 4 = q11EdgeS005G032082F03LogH2 := by
  have hBridge1 : q11EdgeS005G032082F03LogY = N3.frac (-138395427921) (961116199855) := by simp only [q11EdgeS005G032082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (961116199855 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (961116199855 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (923744349623716302021025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-138395427921 : Int) * (-138395427921 : Int) * (923744349623716302021025 : Int) = (19153294469436706382241 : Int) * 961116199855 * 961116199855 := by decide +kernel
  have hBridge6 : (q11EdgeS005G032082F03LogY * q11EdgeS005G032082F03LogY) = N3.frac (19153294469436706382241) (923744349623716302021025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082F03LogY ^ 2) = (q11EdgeS005G032082F03LogY * q11EdgeS005G032082F03LogY) := pow_two q11EdgeS005G032082F03LogY
  have hBridge8 : (q11EdgeS005G032082F03LogY ^ 2) = N3.frac (19153294469436706382241) (923744349623716302021025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082F03LogH2 = N3.frac (1760219649310508110692898770138319392457444109215639975802558175612222496) (8670578407548507379219043800843806166993971474411471018517421264008296875) := by simp only [q11EdgeS005G032082F03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G032082F03LogH3 = N3.frac (1362897011919346637475207662345575613574443777681) (9386339858079168821443422984104557219494962556875) := by simp only [q11EdgeS005G032082F03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (923744349623716302021025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (9386339858079168821443422984104557219494962556875 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (8670578407548507379219043800843806166993971474411471018517421264008296875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (19153294469436706382241 : Int) * (1362897011919346637475207662345575613574443777681 : Int) * (8670578407548507379219043800843806166993971474411471018517421264008296875 : Int) = (26103967800806634849090009969558159058649814333345772099073922810563121 : Int) * 923744349623716302021025 * 9386339858079168821443422984104557219494962556875 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G032082F03LogY ^ 2) * q11EdgeS005G032082F03LogH3) = N3.frac (26103967800806634849090009969558159058649814333345772099073922810563121) (8670578407548507379219043800843806166993971474411471018517421264008296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (8670578407548507379219043800843806166993971474411471018517421264008296875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (8670578407548507379219043800843806166993971474411471018517421264008296875 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 8670578407548507379219043800843806166993971474411471018517421264008296875 + (26103967800806634849090009969558159058649814333345772099073922810563121 : Int) * 5) * (8670578407548507379219043800843806166993971474411471018517421264008296875 : Int) = (1760219649310508110692898770138319392457444109215639975802558175612222496 : Int) * 5 * 8670578407548507379219043800843806166993971474411471018517421264008296875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G032082F03LogY ^ 2) * q11EdgeS005G032082F03LogH3)) = N3.frac (1760219649310508110692898770138319392457444109215639975802558175612222496) (8670578407548507379219043800843806166993971474411471018517421264008296875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8670578407548507379219043800843806166993971474411471018517421264008296875 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8670578407548507379219043800843806166993971474411471018517421264008296875 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1760219649310508110692898770138319392457444109215639975802558175612222496 : Int) * 8670578407548507379219043800843806166993971474411471018517421264008296875 = (1760219649310508110692898770138319392457444109215639975802558175612222496 : Int) * 8670578407548507379219043800843806166993971474411471018517421264008296875 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G032082F03LogY ^ 2) * q11EdgeS005G032082F03LogH3)) = q11EdgeS005G032082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G032082F03LogY ^ 2) 2 3 q11EdgeS005G032082F03LogH3 q11EdgeS005G032082F03LogH2 q11EdgeS005G032082F03LogH3_exact hBridge32
theorem q11EdgeS005G032082F03LogH1_exact : hsum (q11EdgeS005G032082F03LogY ^ 2) 1 5 = q11EdgeS005G032082F03LogH1 := by
  have hBridge1 : q11EdgeS005G032082F03LogY = N3.frac (-138395427921) (961116199855) := by simp only [q11EdgeS005G032082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (961116199855 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (961116199855 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (923744349623716302021025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-138395427921 : Int) * (-138395427921 : Int) * (923744349623716302021025 : Int) = (19153294469436706382241 : Int) * 961116199855 * 961116199855 := by decide +kernel
  have hBridge6 : (q11EdgeS005G032082F03LogY * q11EdgeS005G032082F03LogY) = N3.frac (19153294469436706382241) (923744349623716302021025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082F03LogY ^ 2) = (q11EdgeS005G032082F03LogY * q11EdgeS005G032082F03LogY) := pow_two q11EdgeS005G032082F03LogY
  have hBridge8 : (q11EdgeS005G032082F03LogY ^ 2) = N3.frac (19153294469436706382241) (923744349623716302021025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082F03LogH1 = N3.frac (8110539827764732057123236117914128470420995969389691060776159182068379770271814957665519837077483) (24028193435827001207033683690253605180495305373649429469321602492938386056770076343806792075390625) := by simp only [q11EdgeS005G032082F03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G032082F03LogH2 = N3.frac (1760219649310508110692898770138319392457444109215639975802558175612222496) (8670578407548507379219043800843806166993971474411471018517421264008296875) := by simp only [q11EdgeS005G032082F03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (923744349623716302021025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (8670578407548507379219043800843806166993971474411471018517421264008296875 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (8009397811942333735677894563417868393498435124549809823107200830979462018923358781268930691796875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (19153294469436706382241 : Int) * (1760219649310508110692898770138319392457444109215639975802558175612222496 : Int) * (8009397811942333735677894563417868393498435124549809823107200830979462018923358781268930691796875 : Int) = (33714005274132773815113851498753358974186948279960412556319450362972583782818725465529715093536 : Int) * 923744349623716302021025 * 8670578407548507379219043800843806166993971474411471018517421264008296875 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G032082F03LogY ^ 2) * q11EdgeS005G032082F03LogH2) = N3.frac (33714005274132773815113851498753358974186948279960412556319450362972583782818725465529715093536) (8009397811942333735677894563417868393498435124549809823107200830979462018923358781268930691796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (8009397811942333735677894563417868393498435124549809823107200830979462018923358781268930691796875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (24028193435827001207033683690253605180495305373649429469321602492938386056770076343806792075390625 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 8009397811942333735677894563417868393498435124549809823107200830979462018923358781268930691796875 + (33714005274132773815113851498753358974186948279960412556319450362972583782818725465529715093536 : Int) * 3) * (24028193435827001207033683690253605180495305373649429469321602492938386056770076343806792075390625 : Int) = (8110539827764732057123236117914128470420995969389691060776159182068379770271814957665519837077483 : Int) * 3 * 8009397811942333735677894563417868393498435124549809823107200830979462018923358781268930691796875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G032082F03LogY ^ 2) * q11EdgeS005G032082F03LogH2)) = N3.frac (8110539827764732057123236117914128470420995969389691060776159182068379770271814957665519837077483) (24028193435827001207033683690253605180495305373649429469321602492938386056770076343806792075390625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (24028193435827001207033683690253605180495305373649429469321602492938386056770076343806792075390625 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (24028193435827001207033683690253605180495305373649429469321602492938386056770076343806792075390625 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8110539827764732057123236117914128470420995969389691060776159182068379770271814957665519837077483 : Int) * 24028193435827001207033683690253605180495305373649429469321602492938386056770076343806792075390625 = (8110539827764732057123236117914128470420995969389691060776159182068379770271814957665519837077483 : Int) * 24028193435827001207033683690253605180495305373649429469321602492938386056770076343806792075390625 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G032082F03LogY ^ 2) * q11EdgeS005G032082F03LogH2)) = q11EdgeS005G032082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G032082F03LogY ^ 2) 1 4 q11EdgeS005G032082F03LogH2 q11EdgeS005G032082F03LogH1 q11EdgeS005G032082F03LogH2_exact hBridge32
theorem q11EdgeS005G032082F03LogH0_exact : hsum (q11EdgeS005G032082F03LogY ^ 2) 0 6 = q11EdgeS005G032082F03LogH0 := by
  have hBridge1 : q11EdgeS005G032082F03LogY = N3.frac (-138395427921) (961116199855) := by simp only [q11EdgeS005G032082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (961116199855 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (961116199855 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (923744349623716302021025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-138395427921 : Int) * (-138395427921 : Int) * (923744349623716302021025 : Int) = (19153294469436706382241 : Int) * 961116199855 * 961116199855 := by decide +kernel
  have hBridge6 : (q11EdgeS005G032082F03LogY * q11EdgeS005G032082F03LogY) = N3.frac (19153294469436706382241) (923744349623716302021025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082F03LogY ^ 2) = (q11EdgeS005G032082F03LogY * q11EdgeS005G032082F03LogY) := pow_two q11EdgeS005G032082F03LogY
  have hBridge8 : (q11EdgeS005G032082F03LogY ^ 2) = N3.frac (19153294469436706382241) (923744349623716302021025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G032082F03LogH0 = N3.frac (7450417158546044946767532927628355052769553740469850446507048774080354737230464010768443773653130886069848962729723356676) (7398635972670287486884476211038027481153412874957383474764387784990739378441249724160376325240171874067402877951279296875) := by simp only [q11EdgeS005G032082F03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G032082F03LogH1 = N3.frac (8110539827764732057123236117914128470420995969389691060776159182068379770271814957665519837077483) (24028193435827001207033683690253605180495305373649429469321602492938386056770076343806792075390625) := by simp only [q11EdgeS005G032082F03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (923744349623716302021025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (24028193435827001207033683690253605180495305373649429469321602492938386056770076343806792075390625 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (7398635972670287486884476211038027481153412874957383474764387784990739378441249724160376325240171874067402877951279296875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (19153294469436706382241 : Int) * (8110539827764732057123236117914128470420995969389691060776159182068379770271814957665519837077483 : Int) * (7398635972670287486884476211038027481153412874957383474764387784990739378441249724160376325240171874067402877951279296875 : Int) = (51781185875757459883056716590327571616140865512466971742660989089615358789214286608067448412959012002446084778444059801 : Int) * 923744349623716302021025 * 24028193435827001207033683690253605180495305373649429469321602492938386056770076343806792075390625 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G032082F03LogY ^ 2) * q11EdgeS005G032082F03LogH1) = N3.frac (51781185875757459883056716590327571616140865512466971742660989089615358789214286608067448412959012002446084778444059801) (7398635972670287486884476211038027481153412874957383474764387784990739378441249724160376325240171874067402877951279296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (7398635972670287486884476211038027481153412874957383474764387784990739378441249724160376325240171874067402877951279296875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (7398635972670287486884476211038027481153412874957383474764387784990739378441249724160376325240171874067402877951279296875 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 7398635972670287486884476211038027481153412874957383474764387784990739378441249724160376325240171874067402877951279296875 + (51781185875757459883056716590327571616140865512466971742660989089615358789214286608067448412959012002446084778444059801 : Int) * 1) * (7398635972670287486884476211038027481153412874957383474764387784990739378441249724160376325240171874067402877951279296875 : Int) = (7450417158546044946767532927628355052769553740469850446507048774080354737230464010768443773653130886069848962729723356676 : Int) * 1 * 7398635972670287486884476211038027481153412874957383474764387784990739378441249724160376325240171874067402877951279296875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G032082F03LogY ^ 2) * q11EdgeS005G032082F03LogH1)) = N3.frac (7450417158546044946767532927628355052769553740469850446507048774080354737230464010768443773653130886069848962729723356676) (7398635972670287486884476211038027481153412874957383474764387784990739378441249724160376325240171874067402877951279296875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7398635972670287486884476211038027481153412874957383474764387784990739378441249724160376325240171874067402877951279296875 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (7398635972670287486884476211038027481153412874957383474764387784990739378441249724160376325240171874067402877951279296875 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (7450417158546044946767532927628355052769553740469850446507048774080354737230464010768443773653130886069848962729723356676 : Int) * 7398635972670287486884476211038027481153412874957383474764387784990739378441249724160376325240171874067402877951279296875 = (7450417158546044946767532927628355052769553740469850446507048774080354737230464010768443773653130886069848962729723356676 : Int) * 7398635972670287486884476211038027481153412874957383474764387784990739378441249724160376325240171874067402877951279296875 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G032082F03LogY ^ 2) * q11EdgeS005G032082F03LogH1)) = q11EdgeS005G032082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G032082F03LogY ^ 2) 0 5 q11EdgeS005G032082F03LogH1 q11EdgeS005G032082F03LogH0 q11EdgeS005G032082F03LogH1_exact hBridge32
theorem q11EdgeS005G032082F03LogP0_exact : (q11EdgeS005G032082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G032082F03LogP0 := by
  have hBridge1 : q11EdgeS005G032082F03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G032082F03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G032082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G032082F03LogP1_exact : (q11EdgeS005G032082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G032082F03LogP1 := by
  have hBridge1 : q11EdgeS005G032082F03LogP1 = N3.frac (19153294469436706382241) (923744349623716302021025) := by simp only [q11EdgeS005G032082F03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G032082F03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G032082F03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G032082F03LogY = N3.frac (-138395427921) (961116199855) := by simp only [q11EdgeS005G032082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (961116199855 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (961116199855 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (923744349623716302021025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-138395427921 : Int) * (-138395427921 : Int) * (923744349623716302021025 : Int) = (19153294469436706382241 : Int) * 961116199855 * 961116199855 := by decide +kernel
  have hBridge8 : (q11EdgeS005G032082F03LogY * q11EdgeS005G032082F03LogY) = N3.frac (19153294469436706382241) (923744349623716302021025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082F03LogY ^ 2) = (q11EdgeS005G032082F03LogY * q11EdgeS005G032082F03LogY) := pow_two q11EdgeS005G032082F03LogY
  have hBridge10 : (q11EdgeS005G032082F03LogY ^ 2) = N3.frac (19153294469436706382241) (923744349623716302021025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (923744349623716302021025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (923744349623716302021025 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (19153294469436706382241 : Int) * (923744349623716302021025 : Int) = (19153294469436706382241 : Int) * 1 * 923744349623716302021025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G032082F03LogP0 * (q11EdgeS005G032082F03LogY ^ 2)) = N3.frac (19153294469436706382241) (923744349623716302021025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (923744349623716302021025 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (923744349623716302021025 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (19153294469436706382241 : Int) * 923744349623716302021025 = (19153294469436706382241 : Int) * 923744349623716302021025 := by decide +kernel
  have hBridge19 : (q11EdgeS005G032082F03LogP0 * (q11EdgeS005G032082F03LogY ^ 2)) = q11EdgeS005G032082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082F03LogY ^ 2) 0 q11EdgeS005G032082F03LogP0 q11EdgeS005G032082F03LogP1 q11EdgeS005G032082F03LogP0_exact hBridge19
theorem q11EdgeS005G032082F03LogP2_exact : (q11EdgeS005G032082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G032082F03LogP2 := by
  have hBridge1 : q11EdgeS005G032082F03LogP2 = N3.frac (366848689032954723832297802714348022400182081) (853303623461742620131220271282232474499542050625) := by simp only [q11EdgeS005G032082F03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G032082F03LogP1 = N3.frac (19153294469436706382241) (923744349623716302021025) := by simp only [q11EdgeS005G032082F03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G032082F03LogY = N3.frac (-138395427921) (961116199855) := by simp only [q11EdgeS005G032082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (961116199855 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (961116199855 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (923744349623716302021025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-138395427921 : Int) * (-138395427921 : Int) * (923744349623716302021025 : Int) = (19153294469436706382241 : Int) * 961116199855 * 961116199855 := by decide +kernel
  have hBridge8 : (q11EdgeS005G032082F03LogY * q11EdgeS005G032082F03LogY) = N3.frac (19153294469436706382241) (923744349623716302021025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082F03LogY ^ 2) = (q11EdgeS005G032082F03LogY * q11EdgeS005G032082F03LogY) := pow_two q11EdgeS005G032082F03LogY
  have hBridge10 : (q11EdgeS005G032082F03LogY ^ 2) = N3.frac (19153294469436706382241) (923744349623716302021025) := hBridge9.trans hBridge8
  have hInt11 : (923744349623716302021025 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (923744349623716302021025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (853303623461742620131220271282232474499542050625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (19153294469436706382241 : Int) * (19153294469436706382241 : Int) * (853303623461742620131220271282232474499542050625 : Int) = (366848689032954723832297802714348022400182081 : Int) * 923744349623716302021025 * 923744349623716302021025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G032082F03LogP1 * (q11EdgeS005G032082F03LogY ^ 2)) = N3.frac (366848689032954723832297802714348022400182081) (853303623461742620131220271282232474499542050625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (853303623461742620131220271282232474499542050625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (853303623461742620131220271282232474499542050625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (366848689032954723832297802714348022400182081 : Int) * 853303623461742620131220271282232474499542050625 = (366848689032954723832297802714348022400182081 : Int) * 853303623461742620131220271282232474499542050625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G032082F03LogP1 * (q11EdgeS005G032082F03LogY ^ 2)) = q11EdgeS005G032082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082F03LogY ^ 2) 1 q11EdgeS005G032082F03LogP1 q11EdgeS005G032082F03LogP2 q11EdgeS005G032082F03LogP1_exact hBridge19
theorem q11EdgeS005G032082F03LogP3_exact : (q11EdgeS005G032082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G032082F03LogP3 := by
  have hBridge1 : q11EdgeS005G032082F03LogP3 = N3.frac (7026360966774997834522007258561129200992012031415606335133184823521) (788234400686227943565367618258527833363088315855588274410674660364390625) := by simp only [q11EdgeS005G032082F03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G032082F03LogP2 = N3.frac (366848689032954723832297802714348022400182081) (853303623461742620131220271282232474499542050625) := by simp only [q11EdgeS005G032082F03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G032082F03LogY = N3.frac (-138395427921) (961116199855) := by simp only [q11EdgeS005G032082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (961116199855 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (961116199855 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (923744349623716302021025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-138395427921 : Int) * (-138395427921 : Int) * (923744349623716302021025 : Int) = (19153294469436706382241 : Int) * 961116199855 * 961116199855 := by decide +kernel
  have hBridge8 : (q11EdgeS005G032082F03LogY * q11EdgeS005G032082F03LogY) = N3.frac (19153294469436706382241) (923744349623716302021025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082F03LogY ^ 2) = (q11EdgeS005G032082F03LogY * q11EdgeS005G032082F03LogY) := pow_two q11EdgeS005G032082F03LogY
  have hBridge10 : (q11EdgeS005G032082F03LogY ^ 2) = N3.frac (19153294469436706382241) (923744349623716302021025) := hBridge9.trans hBridge8
  have hInt11 : (853303623461742620131220271282232474499542050625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (923744349623716302021025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (788234400686227943565367618258527833363088315855588274410674660364390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (366848689032954723832297802714348022400182081 : Int) * (19153294469436706382241 : Int) * (788234400686227943565367618258527833363088315855588274410674660364390625 : Int) = (7026360966774997834522007258561129200992012031415606335133184823521 : Int) * 853303623461742620131220271282232474499542050625 * 923744349623716302021025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G032082F03LogP2 * (q11EdgeS005G032082F03LogY ^ 2)) = N3.frac (7026360966774997834522007258561129200992012031415606335133184823521) (788234400686227943565367618258527833363088315855588274410674660364390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (788234400686227943565367618258527833363088315855588274410674660364390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (788234400686227943565367618258527833363088315855588274410674660364390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (7026360966774997834522007258561129200992012031415606335133184823521 : Int) * 788234400686227943565367618258527833363088315855588274410674660364390625 = (7026360966774997834522007258561129200992012031415606335133184823521 : Int) * 788234400686227943565367618258527833363088315855588274410674660364390625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G032082F03LogP2 * (q11EdgeS005G032082F03LogY ^ 2)) = q11EdgeS005G032082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082F03LogY ^ 2) 2 q11EdgeS005G032082F03LogP2 q11EdgeS005G032082F03LogP3 q11EdgeS005G032082F03LogP2_exact hBridge19
theorem q11EdgeS005G032082F03LogP4_exact : (q11EdgeS005G032082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G032082F03LogP4 := by
  have hBridge1 : q11EdgeS005G032082F03LogP4 = N3.frac (134577960645197515469557023389541443791138466363006991581566843939222964164533261953490561) (728127073812939430516172233037988035772585011322709983918836439179951092629396252842630062890625) := by simp only [q11EdgeS005G032082F03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G032082F03LogP3 = N3.frac (7026360966774997834522007258561129200992012031415606335133184823521) (788234400686227943565367618258527833363088315855588274410674660364390625) := by simp only [q11EdgeS005G032082F03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G032082F03LogY = N3.frac (-138395427921) (961116199855) := by simp only [q11EdgeS005G032082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (961116199855 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (961116199855 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (923744349623716302021025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-138395427921 : Int) * (-138395427921 : Int) * (923744349623716302021025 : Int) = (19153294469436706382241 : Int) * 961116199855 * 961116199855 := by decide +kernel
  have hBridge8 : (q11EdgeS005G032082F03LogY * q11EdgeS005G032082F03LogY) = N3.frac (19153294469436706382241) (923744349623716302021025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082F03LogY ^ 2) = (q11EdgeS005G032082F03LogY * q11EdgeS005G032082F03LogY) := pow_two q11EdgeS005G032082F03LogY
  have hBridge10 : (q11EdgeS005G032082F03LogY ^ 2) = N3.frac (19153294469436706382241) (923744349623716302021025) := hBridge9.trans hBridge8
  have hInt11 : (788234400686227943565367618258527833363088315855588274410674660364390625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (923744349623716302021025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (728127073812939430516172233037988035772585011322709983918836439179951092629396252842630062890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7026360966774997834522007258561129200992012031415606335133184823521 : Int) * (19153294469436706382241 : Int) * (728127073812939430516172233037988035772585011322709983918836439179951092629396252842630062890625 : Int) = (134577960645197515469557023389541443791138466363006991581566843939222964164533261953490561 : Int) * 788234400686227943565367618258527833363088315855588274410674660364390625 * 923744349623716302021025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G032082F03LogP3 * (q11EdgeS005G032082F03LogY ^ 2)) = N3.frac (134577960645197515469557023389541443791138466363006991581566843939222964164533261953490561) (728127073812939430516172233037988035772585011322709983918836439179951092629396252842630062890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (728127073812939430516172233037988035772585011322709983918836439179951092629396252842630062890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (728127073812939430516172233037988035772585011322709983918836439179951092629396252842630062890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (134577960645197515469557023389541443791138466363006991581566843939222964164533261953490561 : Int) * 728127073812939430516172233037988035772585011322709983918836439179951092629396252842630062890625 = (134577960645197515469557023389541443791138466363006991581566843939222964164533261953490561 : Int) * 728127073812939430516172233037988035772585011322709983918836439179951092629396252842630062890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G032082F03LogP3 * (q11EdgeS005G032082F03LogY ^ 2)) = q11EdgeS005G032082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082F03LogY ^ 2) 3 q11EdgeS005G032082F03LogP3 q11EdgeS005G032082F03LogP4 q11EdgeS005G032082F03LogP3_exact hBridge19
theorem q11EdgeS005G032082F03LogP5_exact : (q11EdgeS005G032082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G032082F03LogP5 := by
  have hBridge1 : q11EdgeS005G032082F03LogP5 = N3.frac (2577611309333732298778344355138599647866386042197688289327635646702680570969354430101280605155026740296251527201) (672603270242753407898588746458002498286673897723398497705853434999158125312840884014579665930924715824309352541025390625) := by simp only [q11EdgeS005G032082F03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G032082F03LogP4 = N3.frac (134577960645197515469557023389541443791138466363006991581566843939222964164533261953490561) (728127073812939430516172233037988035772585011322709983918836439179951092629396252842630062890625) := by simp only [q11EdgeS005G032082F03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G032082F03LogY = N3.frac (-138395427921) (961116199855) := by simp only [q11EdgeS005G032082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (961116199855 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (961116199855 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (923744349623716302021025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-138395427921 : Int) * (-138395427921 : Int) * (923744349623716302021025 : Int) = (19153294469436706382241 : Int) * 961116199855 * 961116199855 := by decide +kernel
  have hBridge8 : (q11EdgeS005G032082F03LogY * q11EdgeS005G032082F03LogY) = N3.frac (19153294469436706382241) (923744349623716302021025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082F03LogY ^ 2) = (q11EdgeS005G032082F03LogY * q11EdgeS005G032082F03LogY) := pow_two q11EdgeS005G032082F03LogY
  have hBridge10 : (q11EdgeS005G032082F03LogY ^ 2) = N3.frac (19153294469436706382241) (923744349623716302021025) := hBridge9.trans hBridge8
  have hInt11 : (728127073812939430516172233037988035772585011322709983918836439179951092629396252842630062890625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (923744349623716302021025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (672603270242753407898588746458002498286673897723398497705853434999158125312840884014579665930924715824309352541025390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (134577960645197515469557023389541443791138466363006991581566843939222964164533261953490561 : Int) * (19153294469436706382241 : Int) * (672603270242753407898588746458002498286673897723398497705853434999158125312840884014579665930924715824309352541025390625 : Int) = (2577611309333732298778344355138599647866386042197688289327635646702680570969354430101280605155026740296251527201 : Int) * 728127073812939430516172233037988035772585011322709983918836439179951092629396252842630062890625 * 923744349623716302021025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G032082F03LogP4 * (q11EdgeS005G032082F03LogY ^ 2)) = N3.frac (2577611309333732298778344355138599647866386042197688289327635646702680570969354430101280605155026740296251527201) (672603270242753407898588746458002498286673897723398497705853434999158125312840884014579665930924715824309352541025390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (672603270242753407898588746458002498286673897723398497705853434999158125312840884014579665930924715824309352541025390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (672603270242753407898588746458002498286673897723398497705853434999158125312840884014579665930924715824309352541025390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2577611309333732298778344355138599647866386042197688289327635646702680570969354430101280605155026740296251527201 : Int) * 672603270242753407898588746458002498286673897723398497705853434999158125312840884014579665930924715824309352541025390625 = (2577611309333732298778344355138599647866386042197688289327635646702680570969354430101280605155026740296251527201 : Int) * 672603270242753407898588746458002498286673897723398497705853434999158125312840884014579665930924715824309352541025390625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G032082F03LogP4 * (q11EdgeS005G032082F03LogY ^ 2)) = q11EdgeS005G032082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082F03LogY ^ 2) 4 q11EdgeS005G032082F03LogP4 q11EdgeS005G032082F03LogP5 q11EdgeS005G032082F03LogP4_exact hBridge19
theorem q11EdgeS005G032082F03LogP6_exact : (q11EdgeS005G032082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G032082F03LogP6 := by
  have hBridge1 : q11EdgeS005G032082F03LogP6 = N3.frac (49369748435419282223040539782558975631172881383398389699604326378603373721034816227264571948181563116761724700082107408286319914837441) (621313470425176943189871601244832827980865939960198409225313223363795979661108471248867408890686553492374929908157798476470092190905527587890625) := by simp only [q11EdgeS005G032082F03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G032082F03LogP5 = N3.frac (2577611309333732298778344355138599647866386042197688289327635646702680570969354430101280605155026740296251527201) (672603270242753407898588746458002498286673897723398497705853434999158125312840884014579665930924715824309352541025390625) := by simp only [q11EdgeS005G032082F03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G032082F03LogY = N3.frac (-138395427921) (961116199855) := by simp only [q11EdgeS005G032082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (961116199855 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (961116199855 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (923744349623716302021025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-138395427921 : Int) * (-138395427921 : Int) * (923744349623716302021025 : Int) = (19153294469436706382241 : Int) * 961116199855 * 961116199855 := by decide +kernel
  have hBridge8 : (q11EdgeS005G032082F03LogY * q11EdgeS005G032082F03LogY) = N3.frac (19153294469436706382241) (923744349623716302021025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082F03LogY ^ 2) = (q11EdgeS005G032082F03LogY * q11EdgeS005G032082F03LogY) := pow_two q11EdgeS005G032082F03LogY
  have hBridge10 : (q11EdgeS005G032082F03LogY ^ 2) = N3.frac (19153294469436706382241) (923744349623716302021025) := hBridge9.trans hBridge8
  have hInt11 : (672603270242753407898588746458002498286673897723398497705853434999158125312840884014579665930924715824309352541025390625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (923744349623716302021025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (621313470425176943189871601244832827980865939960198409225313223363795979661108471248867408890686553492374929908157798476470092190905527587890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2577611309333732298778344355138599647866386042197688289327635646702680570969354430101280605155026740296251527201 : Int) * (19153294469436706382241 : Int) * (621313470425176943189871601244832827980865939960198409225313223363795979661108471248867408890686553492374929908157798476470092190905527587890625 : Int) = (49369748435419282223040539782558975631172881383398389699604326378603373721034816227264571948181563116761724700082107408286319914837441 : Int) * 672603270242753407898588746458002498286673897723398497705853434999158125312840884014579665930924715824309352541025390625 * 923744349623716302021025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G032082F03LogP5 * (q11EdgeS005G032082F03LogY ^ 2)) = N3.frac (49369748435419282223040539782558975631172881383398389699604326378603373721034816227264571948181563116761724700082107408286319914837441) (621313470425176943189871601244832827980865939960198409225313223363795979661108471248867408890686553492374929908157798476470092190905527587890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (621313470425176943189871601244832827980865939960198409225313223363795979661108471248867408890686553492374929908157798476470092190905527587890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (621313470425176943189871601244832827980865939960198409225313223363795979661108471248867408890686553492374929908157798476470092190905527587890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (49369748435419282223040539782558975631172881383398389699604326378603373721034816227264571948181563116761724700082107408286319914837441 : Int) * 621313470425176943189871601244832827980865939960198409225313223363795979661108471248867408890686553492374929908157798476470092190905527587890625 = (49369748435419282223040539782558975631172881383398389699604326378603373721034816227264571948181563116761724700082107408286319914837441 : Int) * 621313470425176943189871601244832827980865939960198409225313223363795979661108471248867408890686553492374929908157798476470092190905527587890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G032082F03LogP5 * (q11EdgeS005G032082F03LogY ^ 2)) = q11EdgeS005G032082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082F03LogY ^ 2) 5 q11EdgeS005G032082F03LogP5 q11EdgeS005G032082F03LogP6 q11EdgeS005G032082F03LogP5_exact hBridge19
def q11EdgeS005G032082F03LogPositive : QI := ⟨((2729630193859 : Rat) / 1099511627776), ((2729630193913 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G032082F03LogPositive_exact : logPos q11EdgeS005G032082F03LogArgument q11EdgeS005G032082F03LogK = q11EdgeS005G032082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G032082F03LogArgument q11EdgeS005G032082F03LogK q11EdgeS005G032082F03LogDown q11EdgeS005G032082F03LogUp q11EdgeS005G032082F03LogY q11EdgeS005G032082F03LogH0 q11EdgeS005G032082F03LogP6 q11EdgeS005G032082F03LogPositive
    q11EdgeS005G032082F03LogDown_exact q11EdgeS005G032082F03LogUp_exact q11EdgeS005G032082F03LogY_exact q11EdgeS005G032082F03LogH0_exact q11EdgeS005G032082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G032082F03LogDown = N3.frac (411360385967) (549755813888) := by simp only [q11EdgeS005G032082F03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G032082F03LogUp = N3.frac (822720771935) (1099511627776) := by simp only [q11EdgeS005G032082F03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G032082F03LogY = N3.frac (-138395427921) (961116199855) := by simp only [q11EdgeS005G032082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G032082F03LogH0 = N3.frac (7450417158546044946767532927628355052769553740469850446507048774080354737230464010768443773653130886069848962729723356676) (7398635972670287486884476211038027481153412874957383474764387784990739378441249724160376325240171874067402877951279296875) := by simp only [q11EdgeS005G032082F03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G032082F03LogP6 = N3.frac (49369748435419282223040539782558975631172881383398389699604326378603373721034816227264571948181563116761724700082107408286319914837441) (621313470425176943189871601244832827980865939960198409225313223363795979661108471248867408890686553492374929908157798476470092190905527587890625) := by simp only [q11EdgeS005G032082F03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (411360385967 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G032082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (961116199855 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-138395427921 : Int) * 1 < (0 : Int) * 961116199855 := by decide +kernel
  have hBridge16 : q11EdgeS005G032082F03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G032082F03LogY) = N3.frac (138395427921) (961116199855) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-138395427921) (961116199855))
  have hInt18 : (961116199855 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (7398635972670287486884476211038027481153412874957383474764387784990739378441249724160376325240171874067402877951279296875 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (7110948890163368346264765929345017977581225814642870700339523679395880237774158648262087874281543511790715876185823925648236376953125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-138395427921 : Int) * (7450417158546044946767532927628355052769553740469850446507048774080354737230464010768443773653130886069848962729723356676 : Int) * (7110948890163368346264765929345017977581225814642870700339523679395880237774158648262087874281543511790715876185823925648236376953125 : Int) = (-1031103670846940792589992385228584121181364926112531128143215934831669147098489577167688728097953114399058645092818044213123532150596 : Int) * 961116199855 * 7398635972670287486884476211038027481153412874957383474764387784990739378441249724160376325240171874067402877951279296875 := by decide +kernel
  have hBridge22 : (q11EdgeS005G032082F03LogY * q11EdgeS005G032082F03LogH0) = N3.frac (-1031103670846940792589992385228584121181364926112531128143215934831669147098489577167688728097953114399058645092818044213123532150596) (7110948890163368346264765929345017977581225814642870700339523679395880237774158648262087874281543511790715876185823925648236376953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (7110948890163368346264765929345017977581225814642870700339523679395880237774158648262087874281543511790715876185823925648236376953125 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (7110948890163368346264765929345017977581225814642870700339523679395880237774158648262087874281543511790715876185823925648236376953125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-1031103670846940792589992385228584121181364926112531128143215934831669147098489577167688728097953114399058645092818044213123532150596 : Int) * (7110948890163368346264765929345017977581225814642870700339523679395880237774158648262087874281543511790715876185823925648236376953125 : Int) = (-2062207341693881585179984770457168242362729852225062256286431869663338294196979154335377456195906228798117290185636088426247064301192 : Int) * 1 * 7110948890163368346264765929345017977581225814642870700339523679395880237774158648262087874281543511790715876185823925648236376953125 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G032082F03LogY * q11EdgeS005G032082F03LogH0)) = N3.frac (-2062207341693881585179984770457168242362729852225062256286431869663338294196979154335377456195906228798117290185636088426247064301192) (7110948890163368346264765929345017977581225814642870700339523679395880237774158648262087874281543511790715876185823925648236376953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (961116199855 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (621313470425176943189871601244832827980865939960198409225313223363795979661108471248867408890686553492374929908157798476470092190905527587890625 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (597154441613767994754614615113817615083722784866748485026449219711492392159411444623659970005777101394538571352200607435387843641084631866587302015380859375 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (138395427921 : Int) * (49369748435419282223040539782558975631172881383398389699604326378603373721034816227264571948181563116761724700082107408286319914837441 : Int) * (597154441613767994754614615113817615083722784866748485026449219711492392159411444623659970005777101394538571352200607435387843641084631866587302015380859375 : Int) = (6832547461071971796312363668938073724895581986185994607699059393549762164456899470711875222051480065346909377661858638605269505904231924347590161 : Int) * 961116199855 * 621313470425176943189871601244832827980865939960198409225313223363795979661108471248867408890686553492374929908157798476470092190905527587890625 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G032082F03LogY) * q11EdgeS005G032082F03LogP6) = N3.frac (6832547461071971796312363668938073724895581986185994607699059393549762164456899470711875222051480065346909377661858638605269505904231924347590161) (597154441613767994754614615113817615083722784866748485026449219711492392159411444623659970005777101394538571352200607435387843641084631866587302015380859375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (961116199855 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (961116199855 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (923744349623716302021025 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-138395427921 : Int) * (-138395427921 : Int) * (923744349623716302021025 : Int) = (19153294469436706382241 : Int) * 961116199855 * 961116199855 := by decide +kernel
  have hBridge37 : (q11EdgeS005G032082F03LogY * q11EdgeS005G032082F03LogY) = N3.frac (19153294469436706382241) (923744349623716302021025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G032082F03LogY ^ 2) = (q11EdgeS005G032082F03LogY * q11EdgeS005G032082F03LogY) := pow_two q11EdgeS005G032082F03LogY
  have hBridge39 : (q11EdgeS005G032082F03LogY ^ 2) = N3.frac (19153294469436706382241) (923744349623716302021025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (923744349623716302021025 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (923744349623716302021025 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 923744349623716302021025 - (19153294469436706382241 : Int) * 1) * (923744349623716302021025 : Int) = (904591055154279595638784 : Int) * 1 * 923744349623716302021025 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G032082F03LogY ^ 2)) = N3.frac (904591055154279595638784) (923744349623716302021025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (597154441613767994754614615113817615083722784866748485026449219711492392159411444623659970005777101394538571352200607435387843641084631866587302015380859375 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (923744349623716302021025 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (584772796336457710371246749955084564307609785101882492466055590491707332739778687740026804202272667402653236663926791065465401214655490956250316800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (904591055154279595638784 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (6832547461071971796312363668938073724895581986185994607699059393549762164456899470711875222051480065346909377661858638605269505904231924347590161 : Int) * 923744349623716302021025 * (584772796336457710371246749955084564307609785101882492466055590491707332739778687740026804202272667402653236663926791065465401214655490956250316800000000000 : Int) = (6832547461071971796312363668938073724895581986185994607699059393549762164456899470711875222051480065346909377661858638605269505904231924347590161 : Int) * 597154441613767994754614615113817615083722784866748485026449219711492392159411444623659970005777101394538571352200607435387843641084631866587302015380859375 * (904591055154279595638784 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G032082F03LogY) * q11EdgeS005G032082F03LogP6) / ((1 : Rat) - (q11EdgeS005G032082F03LogY ^ 2))) = N3.frac (6832547461071971796312363668938073724895581986185994607699059393549762164456899470711875222051480065346909377661858638605269505904231924347590161) (584772796336457710371246749955084564307609785101882492466055590491707332739778687740026804202272667402653236663926791065465401214655490956250316800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (584772796336457710371246749955084564307609785101882492466055590491707332739778687740026804202272667402653236663926791065465401214655490956250316800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (292386398168228855185623374977542282153804892550941246233027795245853666369889343870013402101136333701326618331963395532732700607327745478125158400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (6832547461071971796312363668938073724895581986185994607699059393549762164456899470711875222051480065346909377661858638605269505904231924347590161 : Int) * (292386398168228855185623374977542282153804892550941246233027795245853666369889343870013402101136333701326618331963395532732700607327745478125158400000000000 : Int) = (6832547461071971796312363668938073724895581986185994607699059393549762164456899470711875222051480065346909377661858638605269505904231924347590161 : Int) * 1 * 584772796336457710371246749955084564307609785101882492466055590491707332739778687740026804202272667402653236663926791065465401214655490956250316800000000000 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G032082F03LogY) * q11EdgeS005G032082F03LogP6) / ((1 : Rat) - (q11EdgeS005G032082F03LogY ^ 2)))) = N3.frac (6832547461071971796312363668938073724895581986185994607699059393549762164456899470711875222051480065346909377661858638605269505904231924347590161) (292386398168228855185623374977542282153804892550941246233027795245853666369889343870013402101136333701326618331963395532732700607327745478125158400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS005G032082F03LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS005G032082F03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS005G032082F03LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G032082F03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((822720771935 : Int) * 549755813888 - (411360385967 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge71 : (q11EdgeS005G032082F03LogUp - q11EdgeS005G032082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (822720771934 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (411360385967 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 549755813888 * (822720771934 : Int) = (1 : Int) * 1099511627776 * (411360385967 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G032082F03LogUp - q11EdgeS005G032082F03LogDown) / q11EdgeS005G032082F03LogDown) = N3.frac (1) (822720771934) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (7110948890163368346264765929345017977581225814642870700339523679395880237774158648262087874281543511790715876185823925648236376953125 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (292386398168228855185623374977542282153804892550941246233027795245853666369889343870013402101136333701326618331963395532732700607327745478125158400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (643250075970103481408371424950593020738370763612070741712661149540878066013756556514029484622499934142918560330319470172011941336121040051875348480000000000 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-2062207341693881585179984770457168242362729852225062256286431869663338294196979154335377456195906228798117290185636088426247064301192 : Int) * 292386398168228855185623374977542282153804892550941246233027795245853666369889343870013402101136333701326618331963395532732700607327745478125158400000000000 - (6832547461071971796312363668938073724895581986185994607699059393549762164456899470711875222051480065346909377661858638605269505904231924347590161 : Int) * 7110948890163368346264765929345017977581225814642870700339523679395880237774158648262087874281543511790715876185823925648236376953125) * (643250075970103481408371424950593020738370763612070741712661149540878066013756556514029484622499934142918560330319470172011941336121040051875348480000000000 : Int) = (-186545431532008638912648188740676516038794638454226153077604214820715207019406523245902538835376001731169726959599433813304697726991098572705176683545961407 : Int) * 7110948890163368346264765929345017977581225814642870700339523679395880237774158648262087874281543511790715876185823925648236376953125 * 292386398168228855185623374977542282153804892550941246233027795245853666369889343870013402101136333701326618331963395532732700607327745478125158400000000000 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G032082F03LogY * q11EdgeS005G032082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G032082F03LogY) * q11EdgeS005G032082F03LogP6) / ((1 : Rat) - (q11EdgeS005G032082F03LogY ^ 2))))) = N3.frac (-186545431532008638912648188740676516038794638454226153077604214820715207019406523245902538835376001731169726959599433813304697726991098572705176683545961407) (643250075970103481408371424950593020738370763612070741712661149540878066013756556514029484622499934142918560330319470172011941336121040051875348480000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G032082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (643250075970103481408371424950593020738370763612070741712661149540878066013756556514029484622499934142918560330319470172011941336121040051875348480000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (31408695115727709053143135983915674840740759941995641685188532692425686817077956861036595928833004596822195328628880379492770573052785158782976000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-186545431532008638912648188740676516038794638454226153077604214820715207019406523245902538835376001731169726959599433813304697726991098572705176683545961407 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 643250075970103481408371424950593020738370763612070741712661149540878066013756556514029484622499934142918560330319470172011941336121040051875348480000000000) * (31408695115727709053143135983915674840740759941995641685188532692425686817077956861036595928833004596822195328628880379492770573052785158782976000000000000000000000 : Int) = (77974730209110487410121364209108497484532335139371997137590997738091378967300672598960156212862476589250791872351485695134948258522790061000254982412888239062168093 : Int) * 643250075970103481408371424950593020738370763612070741712661149540878066013756556514029484622499934142918560330319470172011941336121040051875348480000000000 * 250000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G032082F03LogY * q11EdgeS005G032082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G032082F03LogY) * q11EdgeS005G032082F03LogP6) / ((1 : Rat) - (q11EdgeS005G032082F03LogY ^ 2))))) + ((q11EdgeS005G032082F03LogK : Rat) * L2.lo)) = N3.frac (77974730209110487410121364209108497484532335139371997137590997738091378967300672598960156212862476589250791872351485695134948258522790061000254982412888239062168093) (31408695115727709053143135983915674840740759941995641685188532692425686817077956861036595928833004596822195328628880379492770573052785158782976000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (7110948890163368346264765929345017977581225814642870700339523679395880237774158648262087874281543511790715876185823925648236376953125 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (292386398168228855185623374977542282153804892550941246233027795245853666369889343870013402101136333701326618331963395532732700607327745478125158400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (3216250379850517407041857124752965103691853818060353708563305747704390330068782782570147423112499670714592801651597350860059706680605200259376742400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-2062207341693881585179984770457168242362729852225062256286431869663338294196979154335377456195906228798117290185636088426247064301192 : Int) * 292386398168228855185623374977542282153804892550941246233027795245853666369889343870013402101136333701326618331963395532732700607327745478125158400000000000 + (6832547461071971796312363668938073724895581986185994607699059393549762164456899470711875222051480065346909377661858638605269505904231924347590161 : Int) * 7110948890163368346264765929345017977581225814642870700339523679395880237774158648262087874281543511790715876185823925648236376953125) * (3216250379850517407041857124752965103691853818060353708563305747704390330068782782570147423112499670714592801651597350860059706680605200259376742400000000000 : Int) = (-932727157509727150419657564184510579477335570323427961691929192734196728438937848611460905821218753770716073360365162757962598585639563733632781082082823493 : Int) * 7110948890163368346264765929345017977581225814642870700339523679395880237774158648262087874281543511790715876185823925648236376953125 * 292386398168228855185623374977542282153804892550941246233027795245853666369889343870013402101136333701326618331963395532732700607327745478125158400000000000 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G032082F03LogY * q11EdgeS005G032082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G032082F03LogY) * q11EdgeS005G032082F03LogP6) / ((1 : Rat) - (q11EdgeS005G032082F03LogY ^ 2))))) = N3.frac (-932727157509727150419657564184510579477335570323427961691929192734196728438937848611460905821218753770716073360365162757962598585639563733632781082082823493) (3216250379850517407041857124752965103691853818060353708563305747704390330068782782570147423112499670714592801651597350860059706680605200259376742400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (3216250379850517407041857124752965103691853818060353708563305747704390330068782782570147423112499670714592801651597350860059706680605200259376742400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (822720771934 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (3216250379850517407041857124752965103691853818060353708563305747704390330068782782570147423112499670714592801651597350860059706680605200259376742400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-932727157509727150419657564184510579477335570323427961691929192734196728438937848611460905821218753770716073360365162757962598585639563733632781082082823493 : Int) * 822720771934 + (1 : Int) * 3216250379850517407041857124752965103691853818060353708563305747704390330068782782570147423112499670714592801651597350860059706680605200259376742400000000000) * (3216250379850517407041857124752965103691853818060353708563305747704390330068782782570147423112499670714592801651597350860059706680605200259376742400000000000 : Int) = (-932727157505817864925029831302026256479110687262404803156571485524274825040637318095189198272008995734656247583783772027127897916266954346229107482082823493 : Int) * 3216250379850517407041857124752965103691853818060353708563305747704390330068782782570147423112499670714592801651597350860059706680605200259376742400000000000 * 822720771934 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G032082F03LogY * q11EdgeS005G032082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G032082F03LogY) * q11EdgeS005G032082F03LogP6) / ((1 : Rat) - (q11EdgeS005G032082F03LogY ^ 2))))) + ((q11EdgeS005G032082F03LogUp - q11EdgeS005G032082F03LogDown) / q11EdgeS005G032082F03LogDown)) = N3.frac (-932727157505817864925029831302026256479110687262404803156571485524274825040637318095189198272008995734656247583783772027127897916266954346229107482082823493) (3216250379850517407041857124752965103691853818060353708563305747704390330068782782570147423112499670714592801651597350860059706680605200259376742400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G032082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (3216250379850517407041857124752965103691853818060353708563305747704390330068782782570147423112499670714592801651597350860059706680605200259376742400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (31408695115727709053143135983915674840740759941995641685188532692425686817077956861036595928833004596822195328628880379492770573052785158782976000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-932727157505817864925029831302026256479110687262404803156571485524274825040637318095189198272008995734656247583783772027127897916266954346229107482082823493 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 3216250379850517407041857124752965103691853818060353708563305747704390330068782782570147423112499670714592801651597350860059706680605200259376742400000000000) * (31408695115727709053143135983915674840740759941995641685188532692425686817077956861036595928833004596822195328628880379492770573052785158782976000000000000000000000 : Int) = (77974730210616594144995154384115903669522861833783499311870460666329099913498412063072861849826794402253457662455620418985084605449498341476202392201651953349643747 : Int) * 3216250379850517407041857124752965103691853818060353708563305747704390330068782782570147423112499670714592801651597350860059706680605200259376742400000000000 * 125000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G032082F03LogY * q11EdgeS005G032082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G032082F03LogY) * q11EdgeS005G032082F03LogP6) / ((1 : Rat) - (q11EdgeS005G032082F03LogY ^ 2))))) + ((q11EdgeS005G032082F03LogUp - q11EdgeS005G032082F03LogDown) / q11EdgeS005G032082F03LogDown)) + ((q11EdgeS005G032082F03LogK : Rat) * L2.hi)) = N3.frac (77974730210616594144995154384115903669522861833783499311870460666329099913498412063072861849826794402253457662455620418985084605449498341476202392201651953349643747) (31408695115727709053143135983915674840740759941995641685188532692425686817077956861036595928833004596822195328628880379492770573052785158782976000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (31408695115727709053143135983915674840740759941995641685188532692425686817077956861036595928833004596822195328628880379492770573052785158782976000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (2729630193859 : Int) * 31408695115727709053143135983915674840740759941995641685188532692425686817077956861036595928833004596822195328628880379492770573052785158782976000000000000000000000 ≤ (77974730209110487410121364209108497484532335139371997137590997738091378967300672598960156212862476589250791872351485695134948258522790061000254982412888239062168093 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (77974730209110487410121364209108497484532335139371997137590997738091378967300672598960156212862476589250791872351485695134948258522790061000254982412888239062168093 : Int) * 1099511627776 < ((2729630193859 : Int)+1) * 31408695115727709053143135983915674840740759941995641685188532692425686817077956861036595928833004596822195328628880379492770573052785158782976000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G032082F03LogY * q11EdgeS005G032082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G032082F03LogY) * q11EdgeS005G032082F03LogP6) / ((1 : Rat) - (q11EdgeS005G032082F03LogY ^ 2))))) + ((q11EdgeS005G032082F03LogK : Rat) * L2.lo))) = N3.frac (2729630193859) 1099511627776 := root129_rdn_cert (2729630193859 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (31408695115727709053143135983915674840740759941995641685188532692425686817077956861036595928833004596822195328628880379492770573052785158782976000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((2729630193913 : Int)-1) * 31408695115727709053143135983915674840740759941995641685188532692425686817077956861036595928833004596822195328628880379492770573052785158782976000000000000000000000 < (77974730210616594144995154384115903669522861833783499311870460666329099913498412063072861849826794402253457662455620418985084605449498341476202392201651953349643747 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (77974730210616594144995154384115903669522861833783499311870460666329099913498412063072861849826794402253457662455620418985084605449498341476202392201651953349643747 : Int) * 1099511627776 ≤ (2729630193913 : Int) * 31408695115727709053143135983915674840740759941995641685188532692425686817077956861036595928833004596822195328628880379492770573052785158782976000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G032082F03LogY * q11EdgeS005G032082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G032082F03LogY) * q11EdgeS005G032082F03LogP6) / ((1 : Rat) - (q11EdgeS005G032082F03LogY ^ 2))))) + ((q11EdgeS005G032082F03LogUp - q11EdgeS005G032082F03LogDown) / q11EdgeS005G032082F03LogDown)) + ((q11EdgeS005G032082F03LogK : Rat) * L2.hi))) = N3.frac (2729630193913) 1099511627776 := root129_rup_cert (2729630193913 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G032082F03LogPositive.lo = N3.frac (2729630193859) (1099511627776) := by simp only [q11EdgeS005G032082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G032082F03LogPositive.hi = N3.frac (2729630193913) (1099511627776) := by simp only [q11EdgeS005G032082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (2729630193859 : Int) * 1099511627776 = (2729630193859 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G032082F03LogY * q11EdgeS005G032082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G032082F03LogY) * q11EdgeS005G032082F03LogP6) / ((1 : Rat) - (q11EdgeS005G032082F03LogY ^ 2))))) + ((q11EdgeS005G032082F03LogK : Rat) * L2.lo))) = q11EdgeS005G032082F03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (2729630193913 : Int) * 1099511627776 = (2729630193913 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G032082F03LogY * q11EdgeS005G032082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G032082F03LogY) * q11EdgeS005G032082F03LogP6) / ((1 : Rat) - (q11EdgeS005G032082F03LogY ^ 2))))) + ((q11EdgeS005G032082F03LogUp - q11EdgeS005G032082F03LogDown) / q11EdgeS005G032082F03LogDown)) + ((q11EdgeS005G032082F03LogK : Rat) * L2.hi))) = q11EdgeS005G032082F03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G032082F03LogValue : QI := ⟨((2729630193859 : Rat) / 1099511627776), ((2729630193913 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G032082F03LogValue_exact : logI q11EdgeS005G032082F03LogArgument = q11EdgeS005G032082F03LogValue := by
  refine q11LogI082_exact q11EdgeS005G032082F03LogArgument q11EdgeS005G032082F03LogK q11EdgeS005G032082F03LogPositive q11EdgeS005G032082F03LogValue q11EdgeS005G032082F03LogK_exact q11EdgeS005G032082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G032082F03LogArgument = N3.frac (426628284485631438166959445127891513203234761) (35635021590241195227939553323391644025000000) := by simp only [q11EdgeS005G032082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (35635021590241195227939553323391644025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 35635021590241195227939553323391644025000000 < (426628284485631438166959445127891513203234761 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G032082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G032082F03LogPositive.lo = N3.frac (2729630193859) (1099511627776) := by simp only [q11EdgeS005G032082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G032082F03LogPositive.hi = N3.frac (2729630193913) (1099511627776) := by simp only [q11EdgeS005G032082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G032082F03LogValue.lo = N3.frac (2729630193859) (1099511627776) := by simp only [q11EdgeS005G032082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G032082F03LogValue.hi = N3.frac (2729630193913) (1099511627776) := by simp only [q11EdgeS005G032082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (2729630193859 : Int) * 1099511627776 = (2729630193859 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G032082F03LogPositive.lo = q11EdgeS005G032082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2729630193913 : Int) * 1099511627776 = (2729630193913 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G032082F03LogPositive.hi = q11EdgeS005G032082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G032082F03AtanMagnitude : Rat := ((6835992242629027773727 : Rat) / 819971206410000000000)
def q11EdgeS005G032082F03AtanReduced : Rat := ((819971206410000000000 : Rat) / 6835992242629027773727)
def q11EdgeS005G032082F03AtanRatio : Rat := ((819971206410000000000 : Rat) / 6835992242629027773727)
def q11EdgeS005G032082F03AtanDown : Rat := ((65942722277 : Rat) / 549755813888)
def q11EdgeS005G032082F03AtanUp : Rat := ((131885444555 : Rat) / 1099511627776)
def q11EdgeS005G032082F03AtanIndex : Nat := 0
theorem q11EdgeS005G032082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G032082F03AtanArgument = q11EdgeS005G032082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS005G032082F03AtanArgument = N3.frac (6835992242629027773727) (819971206410000000000) := by simp only [q11EdgeS005G032082F03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (819971206410000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 819971206410000000000 ≤ (6835992242629027773727 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G032082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G032082F03AtanMagnitude = N3.frac (6835992242629027773727) (819971206410000000000) := by simp only [q11EdgeS005G032082F03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (819971206410000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (819971206410000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (6835992242629027773727 : Int) * 819971206410000000000 = (6835992242629027773727 : Int) * 819971206410000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G032082F03AtanArgument = q11EdgeS005G032082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G032082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS005G032082F03AtanMagnitude = q11EdgeS005G032082F03AtanReduced := by
  have hBridge1 : q11EdgeS005G032082F03AtanMagnitude = N3.frac (6835992242629027773727) (819971206410000000000) := by simp only [q11EdgeS005G032082F03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (819971206410000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 819971206410000000000 < (6835992242629027773727 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G032082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (819971206410000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (6835992242629027773727 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (6835992242629027773727 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 819971206410000000000 * (6835992242629027773727 : Int) = (819971206410000000000 : Int) * 1 * (6835992242629027773727 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G032082F03AtanMagnitude) = N3.frac (819971206410000000000) (6835992242629027773727) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G032082F03AtanReduced = N3.frac (819971206410000000000) (6835992242629027773727) := by simp only [q11EdgeS005G032082F03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (6835992242629027773727 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (6835992242629027773727 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (819971206410000000000 : Int) * 6835992242629027773727 = (819971206410000000000 : Int) * 6835992242629027773727 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G032082F03AtanMagnitude) = q11EdgeS005G032082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G032082F03AtanIndex_exact : atIdx q11EdgeS005G032082F03AtanReduced = q11EdgeS005G032082F03AtanIndex := by
  have hBridge1 : q11EdgeS005G032082F03AtanReduced = N3.frac (819971206410000000000) (6835992242629027773727) := by simp only [q11EdgeS005G032082F03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (6835992242629027773727 : Int) := by decide +kernel
  have hInt11 : 0 < (8 : Int) := by decide +kernel
  have hInt12 : (819971206410000000000 : Int) * 8 < (1 : Int) * 6835992242629027773727 := by decide +kernel
  have hBridge13 : q11EdgeS005G032082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS005G032082F03AtanIndex]
theorem q11EdgeS005G032082F03AtanRatio_exact : (q11EdgeS005G032082F03AtanReduced - (q11EdgeS005G032082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS005G032082F03AtanReduced * ((q11EdgeS005G032082F03AtanIndex : Rat) / 4)) = q11EdgeS005G032082F03AtanRatio := by
  have hBridge1 : q11EdgeS005G032082F03AtanReduced = N3.frac (819971206410000000000) (6835992242629027773727) := by simp only [q11EdgeS005G032082F03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS005G032082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS005G032082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS005G032082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G032082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (6835992242629027773727 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (6835992242629027773727 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((819971206410000000000 : Int) * 1 - (0 : Int) * 6835992242629027773727) * (6835992242629027773727 : Int) = (819971206410000000000 : Int) * 6835992242629027773727 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeS005G032082F03AtanReduced - ((q11EdgeS005G032082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (819971206410000000000) (6835992242629027773727) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (6835992242629027773727 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (819971206410000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6835992242629027773727 * 1 := by decide +kernel
  have hBridge22 : (q11EdgeS005G032082F03AtanReduced * ((q11EdgeS005G032082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G032082F03AtanReduced * ((q11EdgeS005G032082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (6835992242629027773727 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (6835992242629027773727 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (819971206410000000000 : Int) * 1 * (6835992242629027773727 : Int) = (819971206410000000000 : Int) * 6835992242629027773727 * (1 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G032082F03AtanReduced - ((q11EdgeS005G032082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G032082F03AtanReduced * ((q11EdgeS005G032082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (819971206410000000000) (6835992242629027773727) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G032082F03AtanRatio = N3.frac (819971206410000000000) (6835992242629027773727) := by simp only [q11EdgeS005G032082F03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (6835992242629027773727 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (6835992242629027773727 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (819971206410000000000 : Int) * 6835992242629027773727 = (819971206410000000000 : Int) * 6835992242629027773727 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G032082F03AtanReduced - ((q11EdgeS005G032082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G032082F03AtanReduced * ((q11EdgeS005G032082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G032082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G032082F03AtanDown_exact : rdn q11EdgeS005G032082F03AtanRatio = q11EdgeS005G032082F03AtanDown := by
  have hBridge1 : q11EdgeS005G032082F03AtanRatio = N3.frac (819971206410000000000) (6835992242629027773727) := by simp only [q11EdgeS005G032082F03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (6835992242629027773727 : Nat) := by decide +kernel
  have hInt3 : (131885444554 : Int) * 6835992242629027773727 ≤ (819971206410000000000 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (819971206410000000000 : Int) * 1099511627776 < ((131885444554 : Int)+1) * 6835992242629027773727 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G032082F03AtanRatio) = N3.frac (131885444554) 1099511627776 := root129_rdn_cert (131885444554 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G032082F03AtanDown = N3.frac (65942722277) (549755813888) := by simp only [q11EdgeS005G032082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (131885444554 : Int) * 549755813888 = (65942722277 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G032082F03AtanRatio) = q11EdgeS005G032082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G032082F03AtanUp_exact : rup q11EdgeS005G032082F03AtanRatio = q11EdgeS005G032082F03AtanUp := by
  have hBridge1 : q11EdgeS005G032082F03AtanRatio = N3.frac (819971206410000000000) (6835992242629027773727) := by simp only [q11EdgeS005G032082F03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (6835992242629027773727 : Nat) := by decide +kernel
  have hInt3 : ((131885444555 : Int)-1) * 6835992242629027773727 < (819971206410000000000 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (819971206410000000000 : Int) * 1099511627776 ≤ (131885444555 : Int) * 6835992242629027773727 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G032082F03AtanRatio) = N3.frac (131885444555) 1099511627776 := root129_rup_cert (131885444555 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G032082F03AtanUp = N3.frac (131885444555) (1099511627776) := by simp only [q11EdgeS005G032082F03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (131885444555 : Int) * 1099511627776 = (131885444555 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G032082F03AtanRatio) = q11EdgeS005G032082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G032082F03AtanH0 : Rat := ((8696241153642821075760240272263262294047992452456797899905238169877366571062744719217160067444131544089528894334816152157 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS005G032082F03AtanH1 : Rat := ((9554625434423414765646291606059142817554812150319508384727698900387956548507874349100197379622107 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS005G032082F03AtanH2 : Rat := ((18937199468721751027882487137034685723499638760528368351185439452627752237 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS005G032082F03AtanH3 : Rat := ((8943036462258418993449210033765780010252320470095 : Rat) / (693 * 2 ^ 156))
def q11EdgeS005G032082F03AtanH4 : Rat := ((3285410020348516261859423 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G032082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G032082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G032082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G032082F03AtanP1 : Rat := ((4348442621301552064729 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G032082F03AtanP2 : Rat := ((18908953230751913342527202477160323005843441 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G032082F03AtanP3 : Rat := ((82224498152799301744541193749187089318572389764867510165672092489 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G032082F03AtanP4 : Rat := ((357548512282763221354285056961399811975675821876699295402806842605009390017031802720481 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G032082F03AtanP5 : Rat := ((1554779189993329087507879949151171616754756447283180847742317337598237400784782913420272110607119044806014649 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G032082F03AtanP6 : Rat := ((6760868096479695784738474406314642150105855971822541151883372163310825659348691499027025703687545738733874186549507009683770215121 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G032082F03AtanH6_exact : hsum (-q11EdgeS005G032082F03AtanDown ^ 2) 6 0 = q11EdgeS005G032082F03AtanH6 := by
  have hBridge1 : q11EdgeS005G032082F03AtanDown = N3.frac (65942722277) (549755813888) := by simp only [q11EdgeS005G032082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (65942722277 : Int) * (65942722277 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4348442621301552064729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G032082F03AtanDown * q11EdgeS005G032082F03AtanDown) = N3.frac (4348442621301552064729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082F03AtanDown ^ 2) = (q11EdgeS005G032082F03AtanDown * q11EdgeS005G032082F03AtanDown) := pow_two q11EdgeS005G032082F03AtanDown
  have hBridge8 : (q11EdgeS005G032082F03AtanDown ^ 2) = N3.frac (4348442621301552064729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G032082F03AtanDown ^ 2)) = N3.frac (-4348442621301552064729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4348442621301552064729) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G032082F03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G032082F03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G032082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G032082F03AtanH5_exact : hsum (-q11EdgeS005G032082F03AtanDown ^ 2) 5 1 = q11EdgeS005G032082F03AtanH5 := by
  have hBridge1 : q11EdgeS005G032082F03AtanDown = N3.frac (65942722277) (549755813888) := by simp only [q11EdgeS005G032082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (65942722277 : Int) * (65942722277 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4348442621301552064729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G032082F03AtanDown * q11EdgeS005G032082F03AtanDown) = N3.frac (4348442621301552064729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082F03AtanDown ^ 2) = (q11EdgeS005G032082F03AtanDown * q11EdgeS005G032082F03AtanDown) := pow_two q11EdgeS005G032082F03AtanDown
  have hBridge8 : (q11EdgeS005G032082F03AtanDown ^ 2) = N3.frac (4348442621301552064729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G032082F03AtanDown ^ 2)) = N3.frac (-4348442621301552064729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4348442621301552064729) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G032082F03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G032082F03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G032082F03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G032082F03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-4348442621301552064729 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G032082F03AtanDown ^ 2)) * q11EdgeS005G032082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G032082F03AtanDown ^ 2)) * q11EdgeS005G032082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G032082F03AtanDown ^ 2)) * q11EdgeS005G032082F03AtanH6)) = q11EdgeS005G032082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G032082F03AtanDown ^ 2) 5 0 q11EdgeS005G032082F03AtanH6 q11EdgeS005G032082F03AtanH5 q11EdgeS005G032082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_bad195ead5cfa1dc : q11EdgeS005G032082F03AtanH4 = N3.frac (3285410020348516261859423) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G032082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082F03AtanH4_exact : hsum (-q11EdgeS005G032082F03AtanDown ^ 2) 4 2 = q11EdgeS005G032082F03AtanH4 := by
  have hBridge1 : q11EdgeS005G032082F03AtanDown = N3.frac (65942722277) (549755813888) := by simp only [q11EdgeS005G032082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (65942722277 : Int) * (65942722277 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4348442621301552064729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G032082F03AtanDown * q11EdgeS005G032082F03AtanDown) = N3.frac (4348442621301552064729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082F03AtanDown ^ 2) = (q11EdgeS005G032082F03AtanDown * q11EdgeS005G032082F03AtanDown) := pow_two q11EdgeS005G032082F03AtanDown
  have hBridge8 : (q11EdgeS005G032082F03AtanDown ^ 2) = N3.frac (4348442621301552064729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G032082F03AtanDown ^ 2)) = N3.frac (-4348442621301552064729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4348442621301552064729) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G032082F03AtanH4 = N3.frac (3285410020348516261859423) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_bad195ead5cfa1dc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G032082F03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G032082F03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4348442621301552064729 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-4348442621301552064729 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G032082F03AtanDown ^ 2)) * q11EdgeS005G032082F03AtanH5) = N3.frac (-4348442621301552064729) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-4348442621301552064729 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3285410020348516261859423 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G032082F03AtanDown ^ 2)) * q11EdgeS005G032082F03AtanH5)) = N3.frac (3285410020348516261859423) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3285410020348516261859423 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3285410020348516261859423 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G032082F03AtanDown ^ 2)) * q11EdgeS005G032082F03AtanH5)) = q11EdgeS005G032082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G032082F03AtanDown ^ 2) 4 1 q11EdgeS005G032082F03AtanH5 q11EdgeS005G032082F03AtanH4 q11EdgeS005G032082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_5614f8049e450bf0 : q11EdgeS005G032082F03AtanH3 = N3.frac (8943036462258418993449210033765780010252320470095) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G032082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082F03AtanH3_exact : hsum (-q11EdgeS005G032082F03AtanDown ^ 2) 3 3 = q11EdgeS005G032082F03AtanH3 := by
  have hBridge1 : q11EdgeS005G032082F03AtanDown = N3.frac (65942722277) (549755813888) := by simp only [q11EdgeS005G032082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (65942722277 : Int) * (65942722277 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4348442621301552064729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G032082F03AtanDown * q11EdgeS005G032082F03AtanDown) = N3.frac (4348442621301552064729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082F03AtanDown ^ 2) = (q11EdgeS005G032082F03AtanDown * q11EdgeS005G032082F03AtanDown) := pow_two q11EdgeS005G032082F03AtanDown
  have hBridge8 : (q11EdgeS005G032082F03AtanDown ^ 2) = N3.frac (4348442621301552064729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G032082F03AtanDown ^ 2)) = N3.frac (-4348442621301552064729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4348442621301552064729) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G032082F03AtanH3 = N3.frac (8943036462258418993449210033765780010252320470095) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_5614f8049e450bf0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G032082F03AtanH4 = N3.frac (3285410020348516261859423) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_bad195ead5cfa1dc
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-4348442621301552064729 : Int) * (3285410020348516261859423 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-14286416960934687562298552666603024838394591367 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G032082F03AtanDown ^ 2)) * q11EdgeS005G032082F03AtanH4) = N3.frac (-14286416960934687562298552666603024838394591367) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-14286416960934687562298552666603024838394591367 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8943036462258418993449210033765780010252320470095 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G032082F03AtanDown ^ 2)) * q11EdgeS005G032082F03AtanH4)) = N3.frac (8943036462258418993449210033765780010252320470095) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8943036462258418993449210033765780010252320470095 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8943036462258418993449210033765780010252320470095 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G032082F03AtanDown ^ 2)) * q11EdgeS005G032082F03AtanH4)) = q11EdgeS005G032082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G032082F03AtanDown ^ 2) 3 2 q11EdgeS005G032082F03AtanH4 q11EdgeS005G032082F03AtanH3 q11EdgeS005G032082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_fbb062177054404c : q11EdgeS005G032082F03AtanH2 = N3.frac (18937199468721751027882487137034685723499638760528368351185439452627752237) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G032082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082F03AtanH2_exact : hsum (-q11EdgeS005G032082F03AtanDown ^ 2) 2 4 = q11EdgeS005G032082F03AtanH2 := by
  have hBridge1 : q11EdgeS005G032082F03AtanDown = N3.frac (65942722277) (549755813888) := by simp only [q11EdgeS005G032082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (65942722277 : Int) * (65942722277 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4348442621301552064729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G032082F03AtanDown * q11EdgeS005G032082F03AtanDown) = N3.frac (4348442621301552064729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082F03AtanDown ^ 2) = (q11EdgeS005G032082F03AtanDown * q11EdgeS005G032082F03AtanDown) := pow_two q11EdgeS005G032082F03AtanDown
  have hBridge8 : (q11EdgeS005G032082F03AtanDown ^ 2) = N3.frac (4348442621301552064729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G032082F03AtanDown ^ 2)) = N3.frac (-4348442621301552064729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4348442621301552064729) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G032082F03AtanH2 = N3.frac (18937199468721751027882487137034685723499638760528368351185439452627752237) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_fbb062177054404c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G032082F03AtanH3 = N3.frac (8943036462258418993449210033765780010252320470095) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_5614f8049e450bf0
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-4348442621301552064729 : Int) * (8943036462258418993449210033765780010252320470095 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-38888280916338358177331222639445766138967062065588635945015539148779255 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G032082F03AtanDown ^ 2)) * q11EdgeS005G032082F03AtanH3) = N3.frac (-38888280916338358177331222639445766138967062065588635945015539148779255) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-38888280916338358177331222639445766138967062065588635945015539148779255 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (18937199468721751027882487137034685723499638760528368351185439452627752237 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G032082F03AtanDown ^ 2)) * q11EdgeS005G032082F03AtanH3)) = N3.frac (18937199468721751027882487137034685723499638760528368351185439452627752237) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (18937199468721751027882487137034685723499638760528368351185439452627752237 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (18937199468721751027882487137034685723499638760528368351185439452627752237 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G032082F03AtanDown ^ 2)) * q11EdgeS005G032082F03AtanH3)) = q11EdgeS005G032082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G032082F03AtanDown ^ 2) 2 3 q11EdgeS005G032082F03AtanH3 q11EdgeS005G032082F03AtanH2 q11EdgeS005G032082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_46d8c4f8367b35f1 : q11EdgeS005G032082F03AtanH1 = N3.frac (9554625434423414765646291606059142817554812150319508384727698900387956548507874349100197379622107) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G032082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082F03AtanH1_exact : hsum (-q11EdgeS005G032082F03AtanDown ^ 2) 1 5 = q11EdgeS005G032082F03AtanH1 := by
  have hBridge1 : q11EdgeS005G032082F03AtanDown = N3.frac (65942722277) (549755813888) := by simp only [q11EdgeS005G032082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (65942722277 : Int) * (65942722277 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4348442621301552064729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G032082F03AtanDown * q11EdgeS005G032082F03AtanDown) = N3.frac (4348442621301552064729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082F03AtanDown ^ 2) = (q11EdgeS005G032082F03AtanDown * q11EdgeS005G032082F03AtanDown) := pow_two q11EdgeS005G032082F03AtanDown
  have hBridge8 : (q11EdgeS005G032082F03AtanDown ^ 2) = N3.frac (4348442621301552064729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G032082F03AtanDown ^ 2)) = N3.frac (-4348442621301552064729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4348442621301552064729) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G032082F03AtanH1 = N3.frac (9554625434423414765646291606059142817554812150319508384727698900387956548507874349100197379622107) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_46d8c4f8367b35f1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G032082F03AtanH2 = N3.frac (18937199468721751027882487137034685723499638760528368351185439452627752237) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_fbb062177054404c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4348442621301552064729 : Int) * (18937199468721751027882487137034685723499638760528368351185439452627752237 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-82347325297878770159372732323016137000358643906796104681805228653698854916500007448713598548773 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G032082F03AtanDown ^ 2)) * q11EdgeS005G032082F03AtanH2) = N3.frac (-82347325297878770159372732323016137000358643906796104681805228653698854916500007448713598548773) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-82347325297878770159372732323016137000358643906796104681805228653698854916500007448713598548773 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9554625434423414765646291606059142817554812150319508384727698900387956548507874349100197379622107 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G032082F03AtanDown ^ 2)) * q11EdgeS005G032082F03AtanH2)) = N3.frac (9554625434423414765646291606059142817554812150319508384727698900387956548507874349100197379622107) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9554625434423414765646291606059142817554812150319508384727698900387956548507874349100197379622107 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9554625434423414765646291606059142817554812150319508384727698900387956548507874349100197379622107 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G032082F03AtanDown ^ 2)) * q11EdgeS005G032082F03AtanH2)) = q11EdgeS005G032082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G032082F03AtanDown ^ 2) 1 4 q11EdgeS005G032082F03AtanH2 q11EdgeS005G032082F03AtanH1 q11EdgeS005G032082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_1e6a9930270aca28 : q11EdgeS005G032082F03AtanH0 = N3.frac (8696241153642821075760240272263262294047992452456797899905238169877366571062744719217160067444131544089528894334816152157) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G032082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082F03AtanH0_exact : hsum (-q11EdgeS005G032082F03AtanDown ^ 2) 0 6 = q11EdgeS005G032082F03AtanH0 := by
  have hBridge1 : q11EdgeS005G032082F03AtanDown = N3.frac (65942722277) (549755813888) := by simp only [q11EdgeS005G032082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (65942722277 : Int) * (65942722277 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4348442621301552064729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G032082F03AtanDown * q11EdgeS005G032082F03AtanDown) = N3.frac (4348442621301552064729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G032082F03AtanDown ^ 2) = (q11EdgeS005G032082F03AtanDown * q11EdgeS005G032082F03AtanDown) := pow_two q11EdgeS005G032082F03AtanDown
  have hBridge8 : (q11EdgeS005G032082F03AtanDown ^ 2) = N3.frac (4348442621301552064729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G032082F03AtanDown ^ 2)) = N3.frac (-4348442621301552064729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4348442621301552064729) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G032082F03AtanH0 = N3.frac (8696241153642821075760240272263262294047992452456797899905238169877366571062744719217160067444131544089528894334816152157) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_1e6a9930270aca28
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G032082F03AtanH1 = N3.frac (9554625434423414765646291606059142817554812150319508384727698900387956548507874349100197379622107) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_46d8c4f8367b35f1
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4348442621301552064729 : Int) * (9554625434423414765646291606059142817554812150319508384727698900387956548507874349100197379622107 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-41547740469618634354759660344585503366490528161619553178975375448164688984476705970067617239147348415748928795623364003 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G032082F03AtanDown ^ 2)) * q11EdgeS005G032082F03AtanH1) = N3.frac (-41547740469618634354759660344585503366490528161619553178975375448164688984476705970067617239147348415748928795623364003) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-41547740469618634354759660344585503366490528161619553178975375448164688984476705970067617239147348415748928795623364003 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8696241153642821075760240272263262294047992452456797899905238169877366571062744719217160067444131544089528894334816152157 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G032082F03AtanDown ^ 2)) * q11EdgeS005G032082F03AtanH1)) = N3.frac (8696241153642821075760240272263262294047992452456797899905238169877366571062744719217160067444131544089528894334816152157) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8696241153642821075760240272263262294047992452456797899905238169877366571062744719217160067444131544089528894334816152157 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8696241153642821075760240272263262294047992452456797899905238169877366571062744719217160067444131544089528894334816152157 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G032082F03AtanDown ^ 2)) * q11EdgeS005G032082F03AtanH1)) = q11EdgeS005G032082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G032082F03AtanDown ^ 2) 0 5 q11EdgeS005G032082F03AtanH1 q11EdgeS005G032082F03AtanH0 q11EdgeS005G032082F03AtanH1_exact hBridge33
theorem q11EdgeS005G032082F03AtanP0_exact : (q11EdgeS005G032082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G032082F03AtanP0 := by
  have hBridge1 : q11EdgeS005G032082F03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G032082F03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G032082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_7d584a6aec1d55d2 : q11EdgeS005G032082F03AtanP1 = N3.frac (4348442621301552064729) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G032082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082F03AtanP1_exact : (q11EdgeS005G032082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G032082F03AtanP1 := by
  have hBridge1 : q11EdgeS005G032082F03AtanP1 = N3.frac (4348442621301552064729) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_7d584a6aec1d55d2
  have hBridge2 : q11EdgeS005G032082F03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G032082F03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G032082F03AtanDown = N3.frac (65942722277) (549755813888) := by simp only [q11EdgeS005G032082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (65942722277 : Int) * (65942722277 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4348442621301552064729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G032082F03AtanDown * q11EdgeS005G032082F03AtanDown) = N3.frac (4348442621301552064729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082F03AtanDown ^ 2) = (q11EdgeS005G032082F03AtanDown * q11EdgeS005G032082F03AtanDown) := pow_two q11EdgeS005G032082F03AtanDown
  have hBridge10 : (q11EdgeS005G032082F03AtanDown ^ 2) = N3.frac (4348442621301552064729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4348442621301552064729 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4348442621301552064729 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G032082F03AtanP0 * (q11EdgeS005G032082F03AtanDown ^ 2)) = N3.frac (4348442621301552064729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4348442621301552064729 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (4348442621301552064729 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G032082F03AtanP0 * (q11EdgeS005G032082F03AtanDown ^ 2)) = q11EdgeS005G032082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082F03AtanDown ^ 2) 0 q11EdgeS005G032082F03AtanP0 q11EdgeS005G032082F03AtanP1 q11EdgeS005G032082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ab5c1c1e762d95d4 : q11EdgeS005G032082F03AtanP2 = N3.frac (18908953230751913342527202477160323005843441) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G032082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082F03AtanP2_exact : (q11EdgeS005G032082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G032082F03AtanP2 := by
  have hBridge1 : q11EdgeS005G032082F03AtanP2 = N3.frac (18908953230751913342527202477160323005843441) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ab5c1c1e762d95d4
  have hBridge2 : q11EdgeS005G032082F03AtanP1 = N3.frac (4348442621301552064729) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_7d584a6aec1d55d2
  have hBridge3 : q11EdgeS005G032082F03AtanDown = N3.frac (65942722277) (549755813888) := by simp only [q11EdgeS005G032082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (65942722277 : Int) * (65942722277 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4348442621301552064729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G032082F03AtanDown * q11EdgeS005G032082F03AtanDown) = N3.frac (4348442621301552064729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082F03AtanDown ^ 2) = (q11EdgeS005G032082F03AtanDown * q11EdgeS005G032082F03AtanDown) := pow_two q11EdgeS005G032082F03AtanDown
  have hBridge10 : (q11EdgeS005G032082F03AtanDown ^ 2) = N3.frac (4348442621301552064729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4348442621301552064729 : Int) * (4348442621301552064729 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (18908953230751913342527202477160323005843441 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G032082F03AtanP1 * (q11EdgeS005G032082F03AtanDown ^ 2)) = N3.frac (18908953230751913342527202477160323005843441) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18908953230751913342527202477160323005843441 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (18908953230751913342527202477160323005843441 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G032082F03AtanP1 * (q11EdgeS005G032082F03AtanDown ^ 2)) = q11EdgeS005G032082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082F03AtanDown ^ 2) 1 q11EdgeS005G032082F03AtanP1 q11EdgeS005G032082F03AtanP2 q11EdgeS005G032082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_004c82115f551e58 : q11EdgeS005G032082F03AtanP3 = N3.frac (82224498152799301744541193749187089318572389764867510165672092489) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G032082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082F03AtanP3_exact : (q11EdgeS005G032082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G032082F03AtanP3 := by
  have hBridge1 : q11EdgeS005G032082F03AtanP3 = N3.frac (82224498152799301744541193749187089318572389764867510165672092489) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_004c82115f551e58
  have hBridge2 : q11EdgeS005G032082F03AtanP2 = N3.frac (18908953230751913342527202477160323005843441) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ab5c1c1e762d95d4
  have hBridge3 : q11EdgeS005G032082F03AtanDown = N3.frac (65942722277) (549755813888) := by simp only [q11EdgeS005G032082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (65942722277 : Int) * (65942722277 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4348442621301552064729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G032082F03AtanDown * q11EdgeS005G032082F03AtanDown) = N3.frac (4348442621301552064729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082F03AtanDown ^ 2) = (q11EdgeS005G032082F03AtanDown * q11EdgeS005G032082F03AtanDown) := pow_two q11EdgeS005G032082F03AtanDown
  have hBridge10 : (q11EdgeS005G032082F03AtanDown ^ 2) = N3.frac (4348442621301552064729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (18908953230751913342527202477160323005843441 : Int) * (4348442621301552064729 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (82224498152799301744541193749187089318572389764867510165672092489 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G032082F03AtanP2 * (q11EdgeS005G032082F03AtanDown ^ 2)) = N3.frac (82224498152799301744541193749187089318572389764867510165672092489) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (82224498152799301744541193749187089318572389764867510165672092489 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (82224498152799301744541193749187089318572389764867510165672092489 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G032082F03AtanP2 * (q11EdgeS005G032082F03AtanDown ^ 2)) = q11EdgeS005G032082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082F03AtanDown ^ 2) 2 q11EdgeS005G032082F03AtanP2 q11EdgeS005G032082F03AtanP3 q11EdgeS005G032082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_682751f905e19d0c : q11EdgeS005G032082F03AtanP4 = N3.frac (357548512282763221354285056961399811975675821876699295402806842605009390017031802720481) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G032082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082F03AtanP4_exact : (q11EdgeS005G032082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G032082F03AtanP4 := by
  have hBridge1 : q11EdgeS005G032082F03AtanP4 = N3.frac (357548512282763221354285056961399811975675821876699295402806842605009390017031802720481) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_682751f905e19d0c
  have hBridge2 : q11EdgeS005G032082F03AtanP3 = N3.frac (82224498152799301744541193749187089318572389764867510165672092489) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_004c82115f551e58
  have hBridge3 : q11EdgeS005G032082F03AtanDown = N3.frac (65942722277) (549755813888) := by simp only [q11EdgeS005G032082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (65942722277 : Int) * (65942722277 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4348442621301552064729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G032082F03AtanDown * q11EdgeS005G032082F03AtanDown) = N3.frac (4348442621301552064729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082F03AtanDown ^ 2) = (q11EdgeS005G032082F03AtanDown * q11EdgeS005G032082F03AtanDown) := pow_two q11EdgeS005G032082F03AtanDown
  have hBridge10 : (q11EdgeS005G032082F03AtanDown ^ 2) = N3.frac (4348442621301552064729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (82224498152799301744541193749187089318572389764867510165672092489 : Int) * (4348442621301552064729 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (357548512282763221354285056961399811975675821876699295402806842605009390017031802720481 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G032082F03AtanP3 * (q11EdgeS005G032082F03AtanDown ^ 2)) = N3.frac (357548512282763221354285056961399811975675821876699295402806842605009390017031802720481) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (357548512282763221354285056961399811975675821876699295402806842605009390017031802720481 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (357548512282763221354285056961399811975675821876699295402806842605009390017031802720481 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G032082F03AtanP3 * (q11EdgeS005G032082F03AtanDown ^ 2)) = q11EdgeS005G032082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082F03AtanDown ^ 2) 3 q11EdgeS005G032082F03AtanP3 q11EdgeS005G032082F03AtanP4 q11EdgeS005G032082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_121ee351eda5f44e : q11EdgeS005G032082F03AtanP5 = N3.frac (1554779189993329087507879949151171616754756447283180847742317337598237400784782913420272110607119044806014649) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G032082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082F03AtanP5_exact : (q11EdgeS005G032082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G032082F03AtanP5 := by
  have hBridge1 : q11EdgeS005G032082F03AtanP5 = N3.frac (1554779189993329087507879949151171616754756447283180847742317337598237400784782913420272110607119044806014649) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_121ee351eda5f44e
  have hBridge2 : q11EdgeS005G032082F03AtanP4 = N3.frac (357548512282763221354285056961399811975675821876699295402806842605009390017031802720481) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_682751f905e19d0c
  have hBridge3 : q11EdgeS005G032082F03AtanDown = N3.frac (65942722277) (549755813888) := by simp only [q11EdgeS005G032082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (65942722277 : Int) * (65942722277 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4348442621301552064729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G032082F03AtanDown * q11EdgeS005G032082F03AtanDown) = N3.frac (4348442621301552064729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082F03AtanDown ^ 2) = (q11EdgeS005G032082F03AtanDown * q11EdgeS005G032082F03AtanDown) := pow_two q11EdgeS005G032082F03AtanDown
  have hBridge10 : (q11EdgeS005G032082F03AtanDown ^ 2) = N3.frac (4348442621301552064729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (357548512282763221354285056961399811975675821876699295402806842605009390017031802720481 : Int) * (4348442621301552064729 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (1554779189993329087507879949151171616754756447283180847742317337598237400784782913420272110607119044806014649 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G032082F03AtanP4 * (q11EdgeS005G032082F03AtanDown ^ 2)) = N3.frac (1554779189993329087507879949151171616754756447283180847742317337598237400784782913420272110607119044806014649) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1554779189993329087507879949151171616754756447283180847742317337598237400784782913420272110607119044806014649 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (1554779189993329087507879949151171616754756447283180847742317337598237400784782913420272110607119044806014649 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G032082F03AtanP4 * (q11EdgeS005G032082F03AtanDown ^ 2)) = q11EdgeS005G032082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082F03AtanDown ^ 2) 4 q11EdgeS005G032082F03AtanP4 q11EdgeS005G032082F03AtanP5 q11EdgeS005G032082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_3b6ae1535df71cef : q11EdgeS005G032082F03AtanP6 = N3.frac (6760868096479695784738474406314642150105855971822541151883372163310825659348691499027025703687545738733874186549507009683770215121) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G032082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082F03AtanP6_exact : (q11EdgeS005G032082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G032082F03AtanP6 := by
  have hBridge1 : q11EdgeS005G032082F03AtanP6 = N3.frac (6760868096479695784738474406314642150105855971822541151883372163310825659348691499027025703687545738733874186549507009683770215121) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_3b6ae1535df71cef
  have hBridge2 : q11EdgeS005G032082F03AtanP5 = N3.frac (1554779189993329087507879949151171616754756447283180847742317337598237400784782913420272110607119044806014649) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_121ee351eda5f44e
  have hBridge3 : q11EdgeS005G032082F03AtanDown = N3.frac (65942722277) (549755813888) := by simp only [q11EdgeS005G032082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (65942722277 : Int) * (65942722277 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4348442621301552064729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G032082F03AtanDown * q11EdgeS005G032082F03AtanDown) = N3.frac (4348442621301552064729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G032082F03AtanDown ^ 2) = (q11EdgeS005G032082F03AtanDown * q11EdgeS005G032082F03AtanDown) := pow_two q11EdgeS005G032082F03AtanDown
  have hBridge10 : (q11EdgeS005G032082F03AtanDown ^ 2) = N3.frac (4348442621301552064729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1554779189993329087507879949151171616754756447283180847742317337598237400784782913420272110607119044806014649 : Int) * (4348442621301552064729 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (6760868096479695784738474406314642150105855971822541151883372163310825659348691499027025703687545738733874186549507009683770215121 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G032082F03AtanP5 * (q11EdgeS005G032082F03AtanDown ^ 2)) = N3.frac (6760868096479695784738474406314642150105855971822541151883372163310825659348691499027025703687545738733874186549507009683770215121) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6760868096479695784738474406314642150105855971822541151883372163310825659348691499027025703687545738733874186549507009683770215121 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (6760868096479695784738474406314642150105855971822541151883372163310825659348691499027025703687545738733874186549507009683770215121 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G032082F03AtanP5 * (q11EdgeS005G032082F03AtanDown ^ 2)) = q11EdgeS005G032082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G032082F03AtanDown ^ 2) 5 q11EdgeS005G032082F03AtanP5 q11EdgeS005G032082F03AtanP6 q11EdgeS005G032082F03AtanP5_exact hBridge19
def q11EdgeS005G032082F03AtanSeries : QI := ⟨((2253105151732296933465366384262914936496433947864213291485822582172996405655629667787562271658942107980222800357171552513526630854497367077325689121019320803 : Rat) / (45045 * 2 ^ 507)), ((2253105151752551960918428923316995991272076165492010867492394793621138540232692092706353265674239289788333009085546856985998701781001802706288129333102585373 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS005G032082F03AtanShifted : QI := ⟨((2253105151732296933465366384262914936496433947864213291485822582172996405655629667787562271658942107980222800357171552513526630854497367077325689121019320803 : Rat) / (45045 * 2 ^ 507)), ((2253105151752551960918428923316995991272076165492010867492394793621138540232692092706353265674239289788333009085546856985998701781001802706288129333102585373 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS005G032082F03AtanPositive : QI := ⟨((522488637174165422619761866004003792449905354239289381534652072611232975332712669804242369601852732088367716373285390927488225822590928638740629173269739973653043694632471 : Rat) / (859165191650390625 * 2 ^ 507)), ((522488637174551756610763576174959399854955221120844959126471746944139859350277793078308547275289626764880034518389233285851254405466772438409379223959309168241815466181097 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS005G032082F03AtanValue : QI := ⟨((199481311273 : Rat) / 137438953472), ((1595850490187 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_5f317fc7b048dc9c : q11EdgeS005G032082F03AtanSeries.lo = N3.frac (2253105151732296933465366384262914936496433947864213291485822582172996405655629667787562271658942107980222800357171552513526630854497367077325689121019320803) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G032082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f91929e1f2dc32c7 : q11EdgeS005G032082F03AtanSeries.hi = N3.frac (2253105151752551960918428923316995991272076165492010867492394793621138540232692092706353265674239289788333009085546856985998701781001802706288129333102585373) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G032082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082F03AtanSeries_exact : atser q11EdgeS005G032082F03AtanRatio = q11EdgeS005G032082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G032082F03AtanRatio q11EdgeS005G032082F03AtanDown q11EdgeS005G032082F03AtanUp q11EdgeS005G032082F03AtanH0 q11EdgeS005G032082F03AtanP6 q11EdgeS005G032082F03AtanSeries
    q11EdgeS005G032082F03AtanDown_exact q11EdgeS005G032082F03AtanUp_exact q11EdgeS005G032082F03AtanH0_exact q11EdgeS005G032082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G032082F03AtanDown = N3.frac (65942722277) (549755813888) := by simp only [q11EdgeS005G032082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G032082F03AtanUp = N3.frac (131885444555) (1099511627776) := by simp only [q11EdgeS005G032082F03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G032082F03AtanH0 = N3.frac (8696241153642821075760240272263262294047992452456797899905238169877366571062744719217160067444131544089528894334816152157) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_1e6a9930270aca28
  have hBridge7 : q11EdgeS005G032082F03AtanP6 = N3.frac (6760868096479695784738474406314642150105855971822541151883372163310825659348691499027025703687545738733874186549507009683770215121) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_3b6ae1535df71cef
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 549755813888 ≤ (65942722277 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G032082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (65942722277 : Int) * (8696241153642821075760240272263262294047992452456797899905238169877366571062744719217160067444131544089528894334816152157 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (573453815248486637053659900912647171686412676401750750254167965253762930943714359760685531180122955625350984702887660173542825501489 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G032082F03AtanDown * q11EdgeS005G032082F03AtanH0) = N3.frac (573453815248486637053659900912647171686412676401750750254167965253762930943714359760685531180122955625350984702887660173542825501489) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (65942722277 : Int) * (6760868096479695784738474406314642150105855971822541151883372163310825659348691499027025703687545738733874186549507009683770215121 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (445830047237590220502456792852278902383068606501255768707048886059438465281996172223689971695608323433062667095893429650841608890008648950517 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G032082F03AtanDown * q11EdgeS005G032082F03AtanP6) = N3.frac (445830047237590220502456792852278902383068606501255768707048886059438465281996172223689971695608323433062667095893429650841608890008648950517) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (445830047237590220502456792852278902383068606501255768707048886059438465281996172223689971695608323433062667095893429650841608890008648950517 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (445830047237590220502456792852278902383068606501255768707048886059438465281996172223689971695608323433062667095893429650841608890008648950517 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G032082F03AtanDown * q11EdgeS005G032082F03AtanP6) / (13 : Rat)) = N3.frac (445830047237590220502456792852278902383068606501255768707048886059438465281996172223689971695608323433062667095893429650841608890008648950517) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((573453815248486637053659900912647171686412676401750750254167965253762930943714359760685531180122955625350984702887660173542825501489 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (445830047237590220502456792852278902383068606501255768707048886059438465281996172223689971695608323433062667095893429650841608890008648950517 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (2253105151732296933465366384262914936496433947864213291485822582172996405655629667787562271658942107980222800357171552513526630854497367077325689121019320803 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G032082F03AtanDown * q11EdgeS005G032082F03AtanH0) - ((q11EdgeS005G032082F03AtanDown * q11EdgeS005G032082F03AtanP6) / (13 : Rat))) = N3.frac (2253105151732296933465366384262914936496433947864213291485822582172996405655629667787562271658942107980222800357171552513526630854497367077325689121019320803) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((573453815248486637053659900912647171686412676401750750254167965253762930943714359760685531180122955625350984702887660173542825501489 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (445830047237590220502456792852278902383068606501255768707048886059438465281996172223689971695608323433062667095893429650841608890008648950517 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (2253105151735386535692722884490996962070900240657727956928876284650136254436021576351966505132452279484073366038562676796501172321977699426933449058246403613 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G032082F03AtanDown * q11EdgeS005G032082F03AtanH0) + ((q11EdgeS005G032082F03AtanDown * q11EdgeS005G032082F03AtanP6) / (13 : Rat))) = N3.frac (2253105151735386535692722884490996962070900240657727956928876284650136254436021576351966505132452279484073366038562676796501172321977699426933449058246403613) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((131885444555 : Int) * 549755813888 - (65942722277 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge43 : (q11EdgeS005G032082F03AtanUp - q11EdgeS005G032082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((2253105151735386535692722884490996962070900240657727956928876284650136254436021576351966505132452279484073366038562676796501172321977699426933449058246403613 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (2253105151752551960918428923316995991272076165492010867492394793621138540232692092706353265674239289788333009085546856985998701781001802706288129333102585373 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G032082F03AtanDown * q11EdgeS005G032082F03AtanH0) + ((q11EdgeS005G032082F03AtanDown * q11EdgeS005G032082F03AtanP6) / (13 : Rat))) + (q11EdgeS005G032082F03AtanUp - q11EdgeS005G032082F03AtanDown)) = N3.frac (2253105151752551960918428923316995991272076165492010867492394793621138540232692092706353265674239289788333009085546856985998701781001802706288129333102585373) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G032082F03AtanSeries.lo = N3.frac (2253105151732296933465366384262914936496433947864213291485822582172996405655629667787562271658942107980222800357171552513526630854497367077325689121019320803) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5f317fc7b048dc9c
  have hBridge52 : q11EdgeS005G032082F03AtanSeries.hi = N3.frac (2253105151752551960918428923316995991272076165492010867492394793621138540232692092706353265674239289788333009085546856985998701781001802706288129333102585373) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f91929e1f2dc32c7
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (2253105151732296933465366384262914936496433947864213291485822582172996405655629667787562271658942107980222800357171552513526630854497367077325689121019320803 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (2253105151732296933465366384262914936496433947864213291485822582172996405655629667787562271658942107980222800357171552513526630854497367077325689121019320803 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G032082F03AtanDown * q11EdgeS005G032082F03AtanH0) - ((q11EdgeS005G032082F03AtanDown * q11EdgeS005G032082F03AtanP6) / (13 : Rat))) = q11EdgeS005G032082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (2253105151752551960918428923316995991272076165492010867492394793621138540232692092706353265674239289788333009085546856985998701781001802706288129333102585373 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (2253105151752551960918428923316995991272076165492010867492394793621138540232692092706353265674239289788333009085546856985998701781001802706288129333102585373 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G032082F03AtanDown * q11EdgeS005G032082F03AtanH0) + ((q11EdgeS005G032082F03AtanDown * q11EdgeS005G032082F03AtanP6) / (13 : Rat))) + (q11EdgeS005G032082F03AtanUp - q11EdgeS005G032082F03AtanDown)) = q11EdgeS005G032082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_ecd3406702e2d8fe : q11EdgeS005G032082F03AtanShifted.lo = N3.frac (2253105151732296933465366384262914936496433947864213291485822582172996405655629667787562271658942107980222800357171552513526630854497367077325689121019320803) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G032082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6d6d131b90e453b7 : q11EdgeS005G032082F03AtanShifted.hi = N3.frac (2253105151752551960918428923316995991272076165492010867492394793621138540232692092706353265674239289788333009085546856985998701781001802706288129333102585373) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G032082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082F03AtanShifted_exact : atanS q11EdgeS005G032082F03AtanReduced = q11EdgeS005G032082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G032082F03AtanReduced q11EdgeS005G032082F03AtanRatio q11EdgeS005G032082F03AtanIndex q11EdgeS005G032082F03AtanSeries q11EdgeS005G032082F03AtanShifted
    q11EdgeS005G032082F03AtanIndex_exact q11EdgeS005G032082F03AtanRatio_exact q11EdgeS005G032082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G032082F03AtanSeries.lo = N3.frac (2253105151732296933465366384262914936496433947864213291485822582172996405655629667787562271658942107980222800357171552513526630854497367077325689121019320803) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5f317fc7b048dc9c
  have hBridge5 : q11EdgeS005G032082F03AtanSeries.hi = N3.frac (2253105151752551960918428923316995991272076165492010867492394793621138540232692092706353265674239289788333009085546856985998701781001802706288129333102585373) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f91929e1f2dc32c7
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (2253105151732296933465366384262914936496433947864213291485822582172996405655629667787562271658942107980222800357171552513526630854497367077325689121019320803 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (2253105151732296933465366384262914936496433947864213291485822582172996405655629667787562271658942107980222800357171552513526630854497367077325689121019320803 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS005G032082F03AtanSeries.lo) = N3.frac (2253105151732296933465366384262914936496433947864213291485822582172996405655629667787562271658942107980222800357171552513526630854497367077325689121019320803) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (2253105151752551960918428923316995991272076165492010867492394793621138540232692092706353265674239289788333009085546856985998701781001802706288129333102585373 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (2253105151752551960918428923316995991272076165492010867492394793621138540232692092706353265674239289788333009085546856985998701781001802706288129333102585373 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS005G032082F03AtanSeries.hi) = N3.frac (2253105151752551960918428923316995991272076165492010867492394793621138540232692092706353265674239289788333009085546856985998701781001802706288129333102585373) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS005G032082F03AtanShifted.lo = N3.frac (2253105151732296933465366384262914936496433947864213291485822582172996405655629667787562271658942107980222800357171552513526630854497367077325689121019320803) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ecd3406702e2d8fe
  have hBridge17 : q11EdgeS005G032082F03AtanShifted.hi = N3.frac (2253105151752551960918428923316995991272076165492010867492394793621138540232692092706353265674239289788333009085546856985998701781001802706288129333102585373) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6d6d131b90e453b7
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (2253105151732296933465366384262914936496433947864213291485822582172996405655629667787562271658942107980222800357171552513526630854497367077325689121019320803 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (2253105151732296933465366384262914936496433947864213291485822582172996405655629667787562271658942107980222800357171552513526630854497367077325689121019320803 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS005G032082F03AtanSeries.lo) = q11EdgeS005G032082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (2253105151752551960918428923316995991272076165492010867492394793621138540232692092706353265674239289788333009085546856985998701781001802706288129333102585373 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (2253105151752551960918428923316995991272076165492010867492394793621138540232692092706353265674239289788333009085546856985998701781001802706288129333102585373 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS005G032082F03AtanSeries.hi) = q11EdgeS005G032082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS005G032082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_6082a073d968ab5d : q11EdgeS005G032082F03AtanPositive.lo = N3.frac (522488637174165422619761866004003792449905354239289381534652072611232975332712669804242369601852732088367716373285390927488225822590928638740629173269739973653043694632471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G032082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_99ccad9f8acd2d39 : q11EdgeS005G032082F03AtanPositive.hi = N3.frac (522488637174551756610763576174959399854955221120844959126471746944139859350277793078308547275289626764880034518389233285851254405466772438409379223959309168241815466181097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G032082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G032082F03AtanPositive_exact : atanP q11EdgeS005G032082F03AtanMagnitude = q11EdgeS005G032082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G032082F03AtanMagnitude q11EdgeS005G032082F03AtanReduced q11EdgeS005G032082F03AtanShifted q11EdgeS005G032082F03AtanPositive
    q11EdgeS005G032082F03AtanReduced_exact q11EdgeS005G032082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G032082F03AtanMagnitude = N3.frac (6835992242629027773727) (819971206410000000000) := by simp only [q11EdgeS005G032082F03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (819971206410000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 819971206410000000000 < (6835992242629027773727 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G032082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G032082F03AtanShifted.lo = N3.frac (2253105151732296933465366384262914936496433947864213291485822582172996405655629667787562271658942107980222800357171552513526630854497367077325689121019320803) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ecd3406702e2d8fe
  have hBridge24 : q11EdgeS005G032082F03AtanShifted.hi = N3.frac (2253105151752551960918428923316995991272076165492010867492394793621138540232692092706353265674239289788333009085546856985998701781001802706288129333102585373) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6d6d131b90e453b7
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (2253105151752551960918428923316995991272076165492010867492394793621138540232692092706353265674239289788333009085546856985998701781001802706288129333102585373 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (522488637174165422619761866004003792449905354239289381534652072611232975332712669804242369601852732088367716373285390927488225822590928638740629173269739973653043694632471 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G032082F03AtanShifted.hi) = N3.frac (522488637174165422619761866004003792449905354239289381534652072611232975332712669804242369601852732088367716373285390927488225822590928638740629173269739973653043694632471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (2253105151732296933465366384262914936496433947864213291485822582172996405655629667787562271658942107980222800357171552513526630854497367077325689121019320803 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (522488637174551756610763576174959399854955221120844959126471746944139859350277793078308547275289626764880034518389233285851254405466772438409379223959309168241815466181097 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G032082F03AtanShifted.lo) = N3.frac (522488637174551756610763576174959399854955221120844959126471746944139859350277793078308547275289626764880034518389233285851254405466772438409379223959309168241815466181097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G032082F03AtanPositive.lo = N3.frac (522488637174165422619761866004003792449905354239289381534652072611232975332712669804242369601852732088367716373285390927488225822590928638740629173269739973653043694632471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6082a073d968ab5d
  have hBridge46 : q11EdgeS005G032082F03AtanPositive.hi = N3.frac (522488637174551756610763576174959399854955221120844959126471746944139859350277793078308547275289626764880034518389233285851254405466772438409379223959309168241815466181097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_99ccad9f8acd2d39
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (522488637174165422619761866004003792449905354239289381534652072611232975332712669804242369601852732088367716373285390927488225822590928638740629173269739973653043694632471 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (522488637174165422619761866004003792449905354239289381534652072611232975332712669804242369601852732088367716373285390927488225822590928638740629173269739973653043694632471 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G032082F03AtanShifted.hi) = q11EdgeS005G032082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (522488637174551756610763576174959399854955221120844959126471746944139859350277793078308547275289626764880034518389233285851254405466772438409379223959309168241815466181097 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (522488637174551756610763576174959399854955221120844959126471746944139859350277793078308547275289626764880034518389233285851254405466772438409379223959309168241815466181097 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G032082F03AtanShifted.lo) = q11EdgeS005G032082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G032082F03AtanValue_exact : atanI q11EdgeS005G032082F03AtanArgument = q11EdgeS005G032082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G032082F03AtanArgument q11EdgeS005G032082F03AtanMagnitude q11EdgeS005G032082F03AtanPositive q11EdgeS005G032082F03AtanValue
    q11EdgeS005G032082F03AtanMagnitude_exact q11EdgeS005G032082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G032082F03AtanArgument = N3.frac (6835992242629027773727) (819971206410000000000) := by simp only [q11EdgeS005G032082F03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (819971206410000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 819971206410000000000 ≤ (6835992242629027773727 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G032082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G032082F03AtanPositive.lo = N3.frac (522488637174165422619761866004003792449905354239289381534652072611232975332712669804242369601852732088367716373285390927488225822590928638740629173269739973653043694632471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6082a073d968ab5d
  have hBridge10 : q11EdgeS005G032082F03AtanPositive.hi = N3.frac (522488637174551756610763576174959399854955221120844959126471746944139859350277793078308547275289626764880034518389233285851254405466772438409379223959309168241815466181097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_99ccad9f8acd2d39
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1595850490184 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (522488637174165422619761866004003792449905354239289381534652072611232975332712669804242369601852732088367716373285390927488225822590928638740629173269739973653043694632471 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 358680341774006456596235552558699939954392668006878630247544920950189395584641411422747211879772950651274957024114945624571916393564067613632349668076625742201263275114496 rfl
  have hInt13 : (522488637174165422619761866004003792449905354239289381534652072611232975332712669804242369601852732088367716373285390927488225822590928638740629173269739973653043694632471 : Int) * 1099511627776 < ((1595850490184 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1304716655392250763979608314344991226268076534161051008008935680402271551707625014549910456214238701414717503536283375941246011488196864119563235398574257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS005G032082F03AtanPositive.lo) = N3.frac (1595850490184) 1099511627776 := root129_rdn_cert (1595850490184 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1595850490187 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (522488637174551756610763576174959399854955221120844959126471746944139859350277793078308547275289626764880034518389233285851254405466772438409379223959309168241815466181097 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 63488940226697928742980366173788574984357287918319495373092175678073328466548918615181589394526450184202283964644771518579127066763756491099260267611967210190240871350271 rfl
  have hInt17 : (522488637174551756610763576174959399854955221120844959126471746944139859350277793078308547275289626764880034518389233285851254405466772438409379223959309168241815466181097 : Int) * 1099511627776 ≤ (1595850490187 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 296496118202700778617234794699256356196303456622720185882461680952518338669800117822115532941460739168487390563006457481934035338288507986652652635863232789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS005G032082F03AtanPositive.hi) = N3.frac (1595850490187) 1099511627776 := root129_rup_cert (1595850490187 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G032082F03AtanValue.lo = N3.frac (199481311273) (137438953472) := by simp only [q11EdgeS005G032082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G032082F03AtanValue.hi = N3.frac (1595850490187) (1099511627776) := by simp only [q11EdgeS005G032082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1595850490184 : Int) * 137438953472 = (199481311273 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G032082F03AtanPositive.lo) = q11EdgeS005G032082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1595850490187 : Int) * 1099511627776 = (1595850490187 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G032082F03AtanPositive.hi) = q11EdgeS005G032082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G032082F03 : EV := ⟨⟨((392263997073 : Rat) / 274877906944), ((1569055988387 : Rat) / 1099511627776)⟩, ⟨((2729630193859 : Rat) / 2199023255552), ((2729630193913 : Rat) / 2199023255552)⟩, ⟨((199481311273 : Rat) / 137438953472), ((1595850490187 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G032082F03AtU_exact : edge q11EdgeS005G032082F03U q11EdgeS005G032082Y = q11EdgeS005G032082F03 := by
  refine q11Edge082_exact q11EdgeS005G032082F03U q11EdgeS005G032082Y q11EdgeS005G032082F03LogArgument q11EdgeS005G032082F03AtanArgument q11EdgeS005G032082F03LogValue q11EdgeS005G032082F03AtanValue q11EdgeS005G032082F03
    q11EdgeS005G032082F03LogArgument_exact q11EdgeS005G032082F03AtanArgument_exact q11EdgeS005G032082F03LogValue_exact q11EdgeS005G032082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G032082F03U = N3.frac (20507976727887083321181) (5969507650572297845000) := by simp only [q11EdgeS005G032082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G032082Y = N3.frac (2148396174000000) (5213543799626461) := by simp only [q11EdgeS005G032082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt17 : 0 < (5969507650572297845000 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 5969507650572297845000 ≤ (20507976727887083321181 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G032082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (5213543799626461 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 5213543799626461 ≤ (2148396174000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G032082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G032082F03LogValue.lo = N3.frac (2729630193859) (1099511627776) := by simp only [q11EdgeS005G032082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G032082F03LogValue.hi = N3.frac (2729630193913) (1099511627776) := by simp only [q11EdgeS005G032082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (2729630193859 : Int) * (2199023255552 : Int) = (2729630193859 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082F03LogValue.lo) = N3.frac (2729630193859) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (2729630193913 : Int) * (2199023255552 : Int) = (2729630193913 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082F03LogValue.hi) = N3.frac (2729630193913) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G032082F03AtanValue.lo = N3.frac (199481311273) (137438953472) := by simp only [q11EdgeS005G032082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G032082F03AtanValue.hi = N3.frac (1595850490187) (1099511627776) := by simp only [q11EdgeS005G032082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((2729630193859 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (530606938307 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082F03LogValue.lo) - (1 : Rat)) = N3.frac (530606938307) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5969507650572297845000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (13127086147804065243057293885440000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (20507976727887083321181 : Int) * (530606938307 : Int) * (13127086147804065243057293885440000 : Int) = (10881674742455373346264055533380567 : Int) * 5969507650572297845000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G032082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082F03LogValue.lo) - (1 : Rat))) = N3.frac (10881674742455373346264055533380567) (13127086147804065243057293885440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (5213543799626461 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (5598000028914806752804864 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (2148396174000000 : Int) * (199481311273 : Int) * (5598000028914806752804864 : Int) = (3348163171276689605484375 : Int) * 5213543799626461 * 137438953472 := by decide +kernel
  have hBridge52 : (q11EdgeS005G032082Y * q11EdgeS005G032082F03AtanValue.lo) = N3.frac (3348163171276689605484375) (5598000028914806752804864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (13127086147804065243057293885440000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (5598000028914806752804864 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (13127086147804065243057293885440000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((10881674742455373346264055533380567 : Int) * 5598000028914806752804864 + (3348163171276689605484375 : Int) * 13127086147804065243057293885440000) * (13127086147804065243057293885440000 : Int) = (18732983452572359403540695533380567 : Int) * 13127086147804065243057293885440000 * 5598000028914806752804864 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G032082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G032082Y * q11EdgeS005G032082F03AtanValue.lo)) = N3.frac (18732983452572359403540695533380567) (13127086147804065243057293885440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((2729630193913 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (530606938361 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082F03LogValue.hi) - (1 : Rat)) = N3.frac (530606938361) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5969507650572297845000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (13127086147804065243057293885440000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (20507976727887083321181 : Int) * (530606938361 : Int) * (13127086147804065243057293885440000 : Int) = (10881674743562804089569958032724341 : Int) * 5969507650572297845000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G032082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082F03LogValue.hi) - (1 : Rat))) = N3.frac (10881674743562804089569958032724341) (13127086147804065243057293885440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (5213543799626461 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (44784000231318454022438912 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (2148396174000000 : Int) * (1595850490187 : Int) * (44784000231318454022438912 : Int) = (26785305370263869879203125 : Int) * 5213543799626461 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G032082Y * q11EdgeS005G032082F03AtanValue.hi) = N3.frac (26785305370263869879203125) (44784000231318454022438912) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (13127086147804065243057293885440000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (44784000231318454022438912 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (13127086147804065243057293885440000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((10881674743562804089569958032724341 : Int) * 44784000231318454022438912 + (26785305370263869879203125 : Int) * 13127086147804065243057293885440000) * (13127086147804065243057293885440000 : Int) = (18732983453694549628561978032724341 : Int) * 13127086147804065243057293885440000 * 44784000231318454022438912 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G032082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G032082Y * q11EdgeS005G032082F03AtanValue.hi)) = N3.frac (18732983453694549628561978032724341) (13127086147804065243057293885440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (13127086147804065243057293885440000 : Nat) := by decide +kernel
  have hInt79 : (1569055988292 : Int) * 13127086147804065243057293885440000 ≤ (18732983452572359403540695533380567 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (18732983452572359403540695533380567 : Int) * 1099511627776 < ((1569055988292 : Int)+1) * 13127086147804065243057293885440000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G032082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G032082Y * q11EdgeS005G032082F03AtanValue.lo))) = N3.frac (1569055988292) 1099511627776 := root129_rdn_cert (1569055988292 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (13127086147804065243057293885440000 : Nat) := by decide +kernel
  have hInt83 : ((1569055988387 : Int)-1) * 13127086147804065243057293885440000 < (18732983453694549628561978032724341 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (18732983453694549628561978032724341 : Int) * 1099511627776 ≤ (1569055988387 : Int) * 13127086147804065243057293885440000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G032082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G032082Y * q11EdgeS005G032082F03AtanValue.hi))) = N3.frac (1569055988387) 1099511627776 := root129_rup_cert (1569055988387 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G032082F03.g.lo = N3.frac (392263997073) (274877906944) := by simp only [q11EdgeS005G032082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1569055988292 : Int) * 274877906944 = (392263997073 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G032082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G032082Y * q11EdgeS005G032082F03AtanValue.lo))) = q11EdgeS005G032082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G032082F03.g.hi = N3.frac (1569055988387) (1099511627776) := by simp only [q11EdgeS005G032082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (1569055988387 : Int) * 1099511627776 = (1569055988387 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G032082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G032082Y * q11EdgeS005G032082F03AtanValue.hi))) = q11EdgeS005G032082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G032082F03.l.lo = N3.frac (2729630193859) (2199023255552) := by simp only [q11EdgeS005G032082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (2729630193859 : Int) * 2199023255552 = (2729630193859 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082F03LogValue.lo) = q11EdgeS005G032082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G032082F03.l.hi = N3.frac (2729630193913) (2199023255552) := by simp only [q11EdgeS005G032082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (2729630193913 : Int) * 2199023255552 = (2729630193913 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G032082F03LogValue.hi) = q11EdgeS005G032082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G032082F03.a.lo = N3.frac (199481311273) (137438953472) := by simp only [q11EdgeS005G032082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (199481311273 : Int) * 137438953472 = (199481311273 : Int) * 137438953472 := by decide +kernel
  have hBridge110 : q11EdgeS005G032082F03AtanValue.lo = q11EdgeS005G032082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G032082F03.a.hi = N3.frac (1595850490187) (1099511627776) := by simp only [q11EdgeS005G032082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (1595850490187 : Int) * 1099511627776 = (1595850490187 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G032082F03AtanValue.hi = q11EdgeS005G032082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G032082F03_exact : edge (q11EdgeS005G032082X + frequencyEdge 3) q11EdgeS005G032082Y = q11EdgeS005G032082F03 := by
  rw [q11EdgeS005G032082F03U_exact]
  exact q11EdgeS005G032082F03AtU_exact

end Li2Lean.P0.Q11Data
end
