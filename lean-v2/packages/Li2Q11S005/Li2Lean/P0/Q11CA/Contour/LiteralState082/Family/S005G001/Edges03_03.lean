/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G001.Coordinates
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

def q11EdgeS005G001082P03U : Rat := ((1720506841426900089279 : Rat) / 1903048450171697511250)
def q11EdgeS005G001082P03LogArgument : Rat := ((7240958013328516977670960451504418170739841 : Rat) / 3621593403700899865335820160369443876562500)
def q11EdgeS005G001082P03AtanArgument : Rat := ((1720506841426900089279 : Rat) / 2069012861712500000000)
theorem q11EdgeS005G001082P03U_exact : q11EdgeS005G001082X - pinnedEdge 3 = q11EdgeS005G001082P03U := by
  have hBridge1 : q11EdgeS005G001082X = N3.frac (11639648491136844135241) (7612193800686790045000) := by simp only [q11EdgeS005G001082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (7612193800686790045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1903048450171697511250 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((11639648491136844135241 : Int) * 32 - (20 : Int) * 7612193800686790045000) * (1903048450171697511250 : Int) = (1720506841426900089279 : Int) * 7612193800686790045000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G001082X - pinnedEdge 3) = N3.frac (1720506841426900089279) (1903048450171697511250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G001082P03U = N3.frac (1720506841426900089279) (1903048450171697511250) := by simp only [q11EdgeS005G001082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (1903048450171697511250 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1903048450171697511250 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1720506841426900089279 : Int) * 1903048450171697511250 = (1720506841426900089279 : Int) * 1903048450171697511250 := by decide +kernel
  have hBridge12 : (q11EdgeS005G001082X - pinnedEdge 3) = q11EdgeS005G001082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G001082P03LogArgument_exact : q11EdgeS005G001082P03U ^ 2 + q11EdgeS005G001082Y ^ 2 = q11EdgeS005G001082P03LogArgument := by
  have hBridge1 : q11EdgeS005G001082P03U = N3.frac (1720506841426900089279) (1903048450171697511250) := by simp only [q11EdgeS005G001082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1903048450171697511250 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1903048450171697511250 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3621593403700899865335820160369443876562500 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1720506841426900089279 : Int) * (1720506841426900089279 : Int) * (3621593403700899865335820160369443876562500 : Int) = (2960143791396768329238304201504418170739841 : Int) * 1903048450171697511250 * 1903048450171697511250 := by decide +kernel
  have hBridge6 : (q11EdgeS005G001082P03U * q11EdgeS005G001082P03U) = N3.frac (2960143791396768329238304201504418170739841) (3621593403700899865335820160369443876562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082P03U ^ 2) = (q11EdgeS005G001082P03U * q11EdgeS005G001082P03U) := pow_two q11EdgeS005G001082P03U
  have hBridge8 : (q11EdgeS005G001082P03U ^ 2) = N3.frac (2960143791396768329238304201504418170739841) (3621593403700899865335820160369443876562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082Y = N3.frac (1655210289370000000) (1522438760137358009) := by simp only [q11EdgeS005G001082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1522438760137358009 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1522438760137358009 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2317819778368575913814924902636444081 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1655210289370000000 : Int) * (1655210289370000000 : Int) * (2317819778368575913814924902636444081 : Int) = (2739721102036319134996900000000000000 : Int) * 1522438760137358009 * 1522438760137358009 := by decide +kernel
  have hBridge14 : (q11EdgeS005G001082Y * q11EdgeS005G001082Y) = N3.frac (2739721102036319134996900000000000000) (2317819778368575913814924902636444081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G001082Y ^ 2) = (q11EdgeS005G001082Y * q11EdgeS005G001082Y) := pow_two q11EdgeS005G001082Y
  have hBridge16 : (q11EdgeS005G001082Y ^ 2) = N3.frac (2739721102036319134996900000000000000) (2317819778368575913814924902636444081) := hBridge15.trans hBridge14
  have hInt17 : (3621593403700899865335820160369443876562500 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2317819778368575913814924902636444081 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (3621593403700899865335820160369443876562500 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((2960143791396768329238304201504418170739841 : Int) * 2317819778368575913814924902636444081 + (2739721102036319134996900000000000000 : Int) * 3621593403700899865335820160369443876562500) * (3621593403700899865335820160369443876562500 : Int) = (7240958013328516977670960451504418170739841 : Int) * 3621593403700899865335820160369443876562500 * 2317819778368575913814924902636444081 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G001082P03U ^ 2) + (q11EdgeS005G001082Y ^ 2)) = N3.frac (7240958013328516977670960451504418170739841) (3621593403700899865335820160369443876562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G001082P03LogArgument = N3.frac (7240958013328516977670960451504418170739841) (3621593403700899865335820160369443876562500) := by simp only [q11EdgeS005G001082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (3621593403700899865335820160369443876562500 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (3621593403700899865335820160369443876562500 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (7240958013328516977670960451504418170739841 : Int) * 3621593403700899865335820160369443876562500 = (7240958013328516977670960451504418170739841 : Int) * 3621593403700899865335820160369443876562500 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G001082P03U ^ 2) + (q11EdgeS005G001082Y ^ 2)) = q11EdgeS005G001082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G001082P03AtanArgument_exact : q11EdgeS005G001082P03U / q11EdgeS005G001082Y = q11EdgeS005G001082P03AtanArgument := by
  have hBridge1 : q11EdgeS005G001082P03U = N3.frac (1720506841426900089279) (1903048450171697511250) := by simp only [q11EdgeS005G001082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G001082Y = N3.frac (1655210289370000000) (1522438760137358009) := by simp only [q11EdgeS005G001082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1903048450171697511250 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1522438760137358009 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2069012861712500000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1655210289370000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1720506841426900089279 : Int) * 1522438760137358009 * (2069012861712500000000 : Int) = (1720506841426900089279 : Int) * 1903048450171697511250 * (1655210289370000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G001082P03U / q11EdgeS005G001082Y) = N3.frac (1720506841426900089279) (2069012861712500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G001082P03AtanArgument = N3.frac (1720506841426900089279) (2069012861712500000000) := by simp only [q11EdgeS005G001082P03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (2069012861712500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (2069012861712500000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1720506841426900089279 : Int) * 2069012861712500000000 = (1720506841426900089279 : Int) * 2069012861712500000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G001082P03U / q11EdgeS005G001082Y) = q11EdgeS005G001082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G001082P03LogK : Int := 1
def q11EdgeS005G001082P03LogDown : Rat := ((549586649053 : Rat) / 549755813888)
def q11EdgeS005G001082P03LogUp : Rat := ((1099173298107 : Rat) / 1099511627776)
def q11EdgeS005G001082P03LogY : Rat := ((-169164835 : Rat) / 1099342462941)
theorem q11EdgeS005G001082P03LogK_exact : logRed q11EdgeS005G001082P03LogArgument = q11EdgeS005G001082P03LogK := by
  have hBridge1 : q11EdgeS005G001082P03LogArgument = N3.frac (7240958013328516977670960451504418170739841) (3621593403700899865335820160369443876562500) := by simp only [q11EdgeS005G001082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (3621593403700899865335820160369443876562500 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-237090645670565211988972288863257600208239 : Int) * 7240958013328516977670960451504418170739841 + (474035381470253881314414396152687972409468 : Int) * 3621593403700899865335820160369443876562500 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G001082P03LogArgument.num = (7240958013328516977670960451504418170739841 : Int) ∧ q11EdgeS005G001082P03LogArgument.den = (3621593403700899865335820160369443876562500 : Nat) := N3.canonical hInt2 (-237090645670565211988972288863257600208239) (474035381470253881314414396152687972409468) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 7240958013328516977670960451504418170739841 := by decide +kernel
  have hInt6 : (7240958013328516977670960451504418170739841 : Nat) < 2 ^ (142 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 7240958013328516977670960451504418170739841 = 142 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 141 ≤ 3621593403700899865335820160369443876562500 := by decide +kernel
  have hInt9 : (3621593403700899865335820160369443876562500 : Nat) < 2 ^ (141 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 3621593403700899865335820160369443876562500 = 141 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (3621593403700899865335820160369443876562500 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (7243186807401799730671640320738887753125000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (7240958013328516977670960451504418170739841 : Int) * 1 * (7243186807401799730671640320738887753125000 : Int) = (7240958013328516977670960451504418170739841 : Int) * 3621593403700899865335820160369443876562500 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G001082P03LogArgument / pow2z (1 : Int)) = N3.frac (7240958013328516977670960451504418170739841) (7243186807401799730671640320738887753125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (7243186807401799730671640320738887753125000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (7240958013328516977670960451504418170739841 : Int) * 3 ≤ (4 : Int) * 7243186807401799730671640320738887753125000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G001082P03LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (7243186807401799730671640320738887753125000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 7243186807401799730671640320738887753125000 ≤ (7240958013328516977670960451504418170739841 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G001082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (142 : Int) - 141 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G001082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G001082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 7240958013328516977670960451504418170739841 : Int) - (Nat.log2 3621593403700899865335820160369443876562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G001082P03LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS005G001082P03LogDown_exact : rdn (q11EdgeS005G001082P03LogArgument / pow2z q11EdgeS005G001082P03LogK) = q11EdgeS005G001082P03LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G001082P03LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G001082P03LogK]
  have hBridge8 : pow2z q11EdgeS005G001082P03LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082P03LogArgument = N3.frac (7240958013328516977670960451504418170739841) (3621593403700899865335820160369443876562500) := by simp only [q11EdgeS005G001082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (3621593403700899865335820160369443876562500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (7243186807401799730671640320738887753125000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7240958013328516977670960451504418170739841 : Int) * 1 * (7243186807401799730671640320738887753125000 : Int) = (7240958013328516977670960451504418170739841 : Int) * 3621593403700899865335820160369443876562500 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G001082P03LogArgument / pow2z q11EdgeS005G001082P03LogK) = N3.frac (7240958013328516977670960451504418170739841) (7243186807401799730671640320738887753125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (7243186807401799730671640320738887753125000 : Nat) := by decide +kernel
  have hInt17 : (1099173298106 : Int) * 7243186807401799730671640320738887753125000 ≤ (7240958013328516977670960451504418170739841 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (7240958013328516977670960451504418170739841 : Int) * 1099511627776 < ((1099173298106 : Int)+1) * 7243186807401799730671640320738887753125000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G001082P03LogArgument / pow2z q11EdgeS005G001082P03LogK)) = N3.frac (1099173298106) 1099511627776 := root129_rdn_cert (1099173298106 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G001082P03LogDown = N3.frac (549586649053) (549755813888) := by simp only [q11EdgeS005G001082P03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1099173298106 : Int) * 549755813888 = (549586649053 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G001082P03LogArgument / pow2z q11EdgeS005G001082P03LogK)) = q11EdgeS005G001082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G001082P03LogUp_exact : rup (q11EdgeS005G001082P03LogArgument / pow2z q11EdgeS005G001082P03LogK) = q11EdgeS005G001082P03LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G001082P03LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G001082P03LogK]
  have hBridge8 : pow2z q11EdgeS005G001082P03LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082P03LogArgument = N3.frac (7240958013328516977670960451504418170739841) (3621593403700899865335820160369443876562500) := by simp only [q11EdgeS005G001082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (3621593403700899865335820160369443876562500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (7243186807401799730671640320738887753125000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7240958013328516977670960451504418170739841 : Int) * 1 * (7243186807401799730671640320738887753125000 : Int) = (7240958013328516977670960451504418170739841 : Int) * 3621593403700899865335820160369443876562500 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G001082P03LogArgument / pow2z q11EdgeS005G001082P03LogK) = N3.frac (7240958013328516977670960451504418170739841) (7243186807401799730671640320738887753125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (7243186807401799730671640320738887753125000 : Nat) := by decide +kernel
  have hInt17 : ((1099173298107 : Int)-1) * 7243186807401799730671640320738887753125000 < (7240958013328516977670960451504418170739841 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (7240958013328516977670960451504418170739841 : Int) * 1099511627776 ≤ (1099173298107 : Int) * 7243186807401799730671640320738887753125000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G001082P03LogArgument / pow2z q11EdgeS005G001082P03LogK)) = N3.frac (1099173298107) 1099511627776 := root129_rup_cert (1099173298107 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G001082P03LogUp = N3.frac (1099173298107) (1099511627776) := by simp only [q11EdgeS005G001082P03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1099173298107 : Int) * 1099511627776 = (1099173298107 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G001082P03LogArgument / pow2z q11EdgeS005G001082P03LogK)) = q11EdgeS005G001082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G001082P03LogY_exact : logCoordinate q11EdgeS005G001082P03LogDown = q11EdgeS005G001082P03LogY := by
  have hBridge1 : q11EdgeS005G001082P03LogDown = N3.frac (549586649053) (549755813888) := by simp only [q11EdgeS005G001082P03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((549586649053 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-169164835 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G001082P03LogDown - (1 : Rat)) = N3.frac (-169164835) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((549586649053 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1099342462941 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G001082P03LogDown + (1 : Rat)) = N3.frac (1099342462941) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1099342462941 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1099342462941 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-169164835 : Int) * 549755813888 * (1099342462941 : Int) = (-169164835 : Int) * 549755813888 * (1099342462941 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G001082P03LogDown - (1 : Rat)) / (q11EdgeS005G001082P03LogDown + (1 : Rat))) = N3.frac (-169164835) (1099342462941) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G001082P03LogDown = ((q11EdgeS005G001082P03LogDown - (1 : Rat)) / (q11EdgeS005G001082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G001082P03LogDown = N3.frac (-169164835) (1099342462941) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G001082P03LogY = N3.frac (-169164835) (1099342462941) := by simp only [q11EdgeS005G001082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099342462941 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099342462941 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-169164835 : Int) * 1099342462941 = (-169164835 : Int) * 1099342462941 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G001082P03LogDown = q11EdgeS005G001082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G001082P03LogH0 : Rat := ((28361077137228618143130072751359629146195685567283859868140774037958426268241663029957806088531326946552672315978934291236 : Rat) / 28361076913379369211328134532439628234194934374742461006102036118819874900761625283597408071160866280233297747037338785411)
def q11EdgeS005G001082P03LogH1 : Rat := ((7822317915179773080674040559890885344840778502085601526534121387640815719443843741192506564105497 : Rat) / 23466953412141970921547785641330166160558043889423048660612900181750946207943936589526083656311531)
def q11EdgeS005G001082P03LogH2 : Rat := ((19417383671419079209842154557577941014750139680919201044717851153647030176 : Rat) / 97086916715043593934131380365672977608952971273249294429049062093570140255)
def q11EdgeS005G001082P03LogH3 : Rat := ((16066626809680999221595599592428012912121357719271 : Rat) / 112466385596517337028665601214559952112324640120797)
def q11EdgeS005G001082P03LogH4 : Rat := ((1477121401847521794139924 : Rat) / 13294092359077023542064291)
def q11EdgeS005G001082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G001082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G001082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G001082P03LogP1 : Rat := ((28616741400577225 : Rat) / 1208553850825183958369481)
def q11EdgeS005G001082P03LogP2 : Rat := ((818917888387510557109563188700625 : Rat) / 1460602410344381000372280535254025352108112209361)
def q11EdgeS005G001082P03LogP3 : Rat := ((23434761440292152480698782019332755254972718265625 : Rat) / 1765216667546247162438752370284963229253690386786350807800892038064911641)
def q11EdgeS005G001082P03LogP4 : Rat := ((670626507921059198161898174057886612132154692314498761675875390625 : Rat) / 2133359401103815538322525967393651469141640353583913514601172743795540564358539689956916696028321)
def q11EdgeS005G001082P03LogP5 : Rat := ((19191145353549105073925128775805731483428537054448561525769993219847966547353515625 : Rat) / 2578279719398124473757103139312693475835903124976587364191094192619988627341965934872491642832806025475754340639758071401)
def q11EdgeS005G001082P03LogP6 : Rat := ((549188043763403920978645675315227626956727293622994242086203402778855190337793153511780508056640625 : Rat) / 3115989883383078080175070063897933981891884716964927016172573363238997892656014475967455521696602423129241283068230883203856450905042237137312881)
theorem q11EdgeS005G001082P03LogH6_exact : hsum (q11EdgeS005G001082P03LogY ^ 2) 6 0 = q11EdgeS005G001082P03LogH6 := by
  have hBridge1 : q11EdgeS005G001082P03LogY = N3.frac (-169164835) (1099342462941) := by simp only [q11EdgeS005G001082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099342462941 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099342462941 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1208553850825183958369481 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-169164835 : Int) * (-169164835 : Int) * (1208553850825183958369481 : Int) = (28616741400577225 : Int) * 1099342462941 * 1099342462941 := by decide +kernel
  have hBridge6 : (q11EdgeS005G001082P03LogY * q11EdgeS005G001082P03LogY) = N3.frac (28616741400577225) (1208553850825183958369481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082P03LogY ^ 2) = (q11EdgeS005G001082P03LogY * q11EdgeS005G001082P03LogY) := pow_two q11EdgeS005G001082P03LogY
  have hBridge8 : (q11EdgeS005G001082P03LogY ^ 2) = N3.frac (28616741400577225) (1208553850825183958369481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082P03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G001082P03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G001082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G001082P03LogH5_exact : hsum (q11EdgeS005G001082P03LogY ^ 2) 5 1 = q11EdgeS005G001082P03LogH5 := by
  have hBridge1 : q11EdgeS005G001082P03LogY = N3.frac (-169164835) (1099342462941) := by simp only [q11EdgeS005G001082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099342462941 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099342462941 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1208553850825183958369481 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-169164835 : Int) * (-169164835 : Int) * (1208553850825183958369481 : Int) = (28616741400577225 : Int) * 1099342462941 * 1099342462941 := by decide +kernel
  have hBridge6 : (q11EdgeS005G001082P03LogY * q11EdgeS005G001082P03LogY) = N3.frac (28616741400577225) (1208553850825183958369481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082P03LogY ^ 2) = (q11EdgeS005G001082P03LogY * q11EdgeS005G001082P03LogY) := pow_two q11EdgeS005G001082P03LogY
  have hBridge8 : (q11EdgeS005G001082P03LogY ^ 2) = N3.frac (28616741400577225) (1208553850825183958369481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082P03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G001082P03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G001082P03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G001082P03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1208553850825183958369481 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (28616741400577225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1208553850825183958369481 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G001082P03LogY ^ 2) * q11EdgeS005G001082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G001082P03LogY ^ 2) * q11EdgeS005G001082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G001082P03LogY ^ 2) * q11EdgeS005G001082P03LogH6)) = q11EdgeS005G001082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G001082P03LogY ^ 2) 5 0 q11EdgeS005G001082P03LogH6 q11EdgeS005G001082P03LogH5 q11EdgeS005G001082P03LogH6_exact hBridge32
theorem q11EdgeS005G001082P03LogH4_exact : hsum (q11EdgeS005G001082P03LogY ^ 2) 4 2 = q11EdgeS005G001082P03LogH4 := by
  have hBridge1 : q11EdgeS005G001082P03LogY = N3.frac (-169164835) (1099342462941) := by simp only [q11EdgeS005G001082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099342462941 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099342462941 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1208553850825183958369481 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-169164835 : Int) * (-169164835 : Int) * (1208553850825183958369481 : Int) = (28616741400577225 : Int) * 1099342462941 * 1099342462941 := by decide +kernel
  have hBridge6 : (q11EdgeS005G001082P03LogY * q11EdgeS005G001082P03LogY) = N3.frac (28616741400577225) (1208553850825183958369481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082P03LogY ^ 2) = (q11EdgeS005G001082P03LogY * q11EdgeS005G001082P03LogY) := pow_two q11EdgeS005G001082P03LogY
  have hBridge8 : (q11EdgeS005G001082P03LogY ^ 2) = N3.frac (28616741400577225) (1208553850825183958369481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082P03LogH4 = N3.frac (1477121401847521794139924) (13294092359077023542064291) := by simp only [q11EdgeS005G001082P03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G001082P03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G001082P03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1208553850825183958369481 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (13294092359077023542064291 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (28616741400577225 : Int) * (1 : Int) * (13294092359077023542064291 : Int) = (28616741400577225 : Int) * 1208553850825183958369481 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G001082P03LogY ^ 2) * q11EdgeS005G001082P03LogH5) = N3.frac (28616741400577225) (13294092359077023542064291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (13294092359077023542064291 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (13294092359077023542064291 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 13294092359077023542064291 + (28616741400577225 : Int) * 9) * (13294092359077023542064291 : Int) = (1477121401847521794139924 : Int) * 9 * 13294092359077023542064291 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G001082P03LogY ^ 2) * q11EdgeS005G001082P03LogH5)) = N3.frac (1477121401847521794139924) (13294092359077023542064291) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13294092359077023542064291 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (13294092359077023542064291 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1477121401847521794139924 : Int) * 13294092359077023542064291 = (1477121401847521794139924 : Int) * 13294092359077023542064291 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G001082P03LogY ^ 2) * q11EdgeS005G001082P03LogH5)) = q11EdgeS005G001082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G001082P03LogY ^ 2) 4 1 q11EdgeS005G001082P03LogH5 q11EdgeS005G001082P03LogH4 q11EdgeS005G001082P03LogH5_exact hBridge32
theorem q11EdgeS005G001082P03LogH3_exact : hsum (q11EdgeS005G001082P03LogY ^ 2) 3 3 = q11EdgeS005G001082P03LogH3 := by
  have hBridge1 : q11EdgeS005G001082P03LogY = N3.frac (-169164835) (1099342462941) := by simp only [q11EdgeS005G001082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099342462941 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099342462941 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1208553850825183958369481 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-169164835 : Int) * (-169164835 : Int) * (1208553850825183958369481 : Int) = (28616741400577225 : Int) * 1099342462941 * 1099342462941 := by decide +kernel
  have hBridge6 : (q11EdgeS005G001082P03LogY * q11EdgeS005G001082P03LogY) = N3.frac (28616741400577225) (1208553850825183958369481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082P03LogY ^ 2) = (q11EdgeS005G001082P03LogY * q11EdgeS005G001082P03LogY) := pow_two q11EdgeS005G001082P03LogY
  have hBridge8 : (q11EdgeS005G001082P03LogY ^ 2) = N3.frac (28616741400577225) (1208553850825183958369481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082P03LogH3 = N3.frac (16066626809680999221595599592428012912121357719271) (112466385596517337028665601214559952112324640120797) := by simp only [q11EdgeS005G001082P03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G001082P03LogH4 = N3.frac (1477121401847521794139924) (13294092359077023542064291) := by simp only [q11EdgeS005G001082P03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1208553850825183958369481 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (13294092359077023542064291 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (16066626513788191004095085887794278873189234302971 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (28616741400577225 : Int) * (1477121401847521794139924 : Int) * (16066626513788191004095085887794278873189234302971 : Int) = (42270401173928644814947676291276017630900 : Int) * 1208553850825183958369481 * 13294092359077023542064291 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G001082P03LogY ^ 2) * q11EdgeS005G001082P03LogH4) = N3.frac (42270401173928644814947676291276017630900) (16066626513788191004095085887794278873189234302971) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (16066626513788191004095085887794278873189234302971 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (112466385596517337028665601214559952112324640120797 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 16066626513788191004095085887794278873189234302971 + (42270401173928644814947676291276017630900 : Int) * 7) * (112466385596517337028665601214559952112324640120797 : Int) = (16066626809680999221595599592428012912121357719271 : Int) * 7 * 16066626513788191004095085887794278873189234302971 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G001082P03LogY ^ 2) * q11EdgeS005G001082P03LogH4)) = N3.frac (16066626809680999221595599592428012912121357719271) (112466385596517337028665601214559952112324640120797) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (112466385596517337028665601214559952112324640120797 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (112466385596517337028665601214559952112324640120797 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (16066626809680999221595599592428012912121357719271 : Int) * 112466385596517337028665601214559952112324640120797 = (16066626809680999221595599592428012912121357719271 : Int) * 112466385596517337028665601214559952112324640120797 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G001082P03LogY ^ 2) * q11EdgeS005G001082P03LogH4)) = q11EdgeS005G001082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G001082P03LogY ^ 2) 3 2 q11EdgeS005G001082P03LogH4 q11EdgeS005G001082P03LogH3 q11EdgeS005G001082P03LogH4_exact hBridge32
theorem q11EdgeS005G001082P03LogH2_exact : hsum (q11EdgeS005G001082P03LogY ^ 2) 2 4 = q11EdgeS005G001082P03LogH2 := by
  have hBridge1 : q11EdgeS005G001082P03LogY = N3.frac (-169164835) (1099342462941) := by simp only [q11EdgeS005G001082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099342462941 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099342462941 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1208553850825183958369481 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-169164835 : Int) * (-169164835 : Int) * (1208553850825183958369481 : Int) = (28616741400577225 : Int) * 1099342462941 * 1099342462941 := by decide +kernel
  have hBridge6 : (q11EdgeS005G001082P03LogY * q11EdgeS005G001082P03LogY) = N3.frac (28616741400577225) (1208553850825183958369481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082P03LogY ^ 2) = (q11EdgeS005G001082P03LogY * q11EdgeS005G001082P03LogY) := pow_two q11EdgeS005G001082P03LogY
  have hBridge8 : (q11EdgeS005G001082P03LogY ^ 2) = N3.frac (28616741400577225) (1208553850825183958369481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082P03LogH2 = N3.frac (19417383671419079209842154557577941014750139680919201044717851153647030176) (97086916715043593934131380365672977608952971273249294429049062093570140255) := by simp only [q11EdgeS005G001082P03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G001082P03LogH3 = N3.frac (16066626809680999221595599592428012912121357719271) (112466385596517337028665601214559952112324640120797) := by simp only [q11EdgeS005G001082P03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1208553850825183958369481 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (112466385596517337028665601214559952112324640120797 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (19417383343008718786826276073134595521790594254649858885809812418714028051 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (28616741400577225 : Int) * (16066626809680999221595599592428012912121357719271 : Int) * (19417383343008718786826276073134595521790594254649858885809812418714028051 : Int) = (65682072084603175696888669098591909085253868431781607746986600425 : Int) * 1208553850825183958369481 * 112466385596517337028665601214559952112324640120797 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G001082P03LogY ^ 2) * q11EdgeS005G001082P03LogH3) = N3.frac (65682072084603175696888669098591909085253868431781607746986600425) (19417383343008718786826276073134595521790594254649858885809812418714028051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (19417383343008718786826276073134595521790594254649858885809812418714028051 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (97086916715043593934131380365672977608952971273249294429049062093570140255 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 19417383343008718786826276073134595521790594254649858885809812418714028051 + (65682072084603175696888669098591909085253868431781607746986600425 : Int) * 5) * (97086916715043593934131380365672977608952971273249294429049062093570140255 : Int) = (19417383671419079209842154557577941014750139680919201044717851153647030176 : Int) * 5 * 19417383343008718786826276073134595521790594254649858885809812418714028051 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G001082P03LogY ^ 2) * q11EdgeS005G001082P03LogH3)) = N3.frac (19417383671419079209842154557577941014750139680919201044717851153647030176) (97086916715043593934131380365672977608952971273249294429049062093570140255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (97086916715043593934131380365672977608952971273249294429049062093570140255 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (97086916715043593934131380365672977608952971273249294429049062093570140255 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (19417383671419079209842154557577941014750139680919201044717851153647030176 : Int) * 97086916715043593934131380365672977608952971273249294429049062093570140255 = (19417383671419079209842154557577941014750139680919201044717851153647030176 : Int) * 97086916715043593934131380365672977608952971273249294429049062093570140255 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G001082P03LogY ^ 2) * q11EdgeS005G001082P03LogH3)) = q11EdgeS005G001082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G001082P03LogY ^ 2) 2 3 q11EdgeS005G001082P03LogH3 q11EdgeS005G001082P03LogH2 q11EdgeS005G001082P03LogH3_exact hBridge32
theorem q11EdgeS005G001082P03LogH1_exact : hsum (q11EdgeS005G001082P03LogY ^ 2) 1 5 = q11EdgeS005G001082P03LogH1 := by
  have hBridge1 : q11EdgeS005G001082P03LogY = N3.frac (-169164835) (1099342462941) := by simp only [q11EdgeS005G001082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099342462941 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099342462941 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1208553850825183958369481 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-169164835 : Int) * (-169164835 : Int) * (1208553850825183958369481 : Int) = (28616741400577225 : Int) * 1099342462941 * 1099342462941 := by decide +kernel
  have hBridge6 : (q11EdgeS005G001082P03LogY * q11EdgeS005G001082P03LogY) = N3.frac (28616741400577225) (1208553850825183958369481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082P03LogY ^ 2) = (q11EdgeS005G001082P03LogY * q11EdgeS005G001082P03LogY) := pow_two q11EdgeS005G001082P03LogY
  have hBridge8 : (q11EdgeS005G001082P03LogY ^ 2) = N3.frac (28616741400577225) (1208553850825183958369481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082P03LogH1 = N3.frac (7822317915179773080674040559890885344840778502085601526534121387640815719443843741192506564105497) (23466953412141970921547785641330166160558043889423048660612900181750946207943936589526083656311531) := by simp only [q11EdgeS005G001082P03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G001082P03LogH2 = N3.frac (19417383671419079209842154557577941014750139680919201044717851153647030176) (97086916715043593934131380365672977608952971273249294429049062093570140255) := by simp only [q11EdgeS005G001082P03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1208553850825183958369481 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (97086916715043593934131380365672977608952971273249294429049062093570140255 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (23466953412141970921547785641330166160558043889423048660612900181750946207943936589526083656311531 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (28616741400577225 : Int) * (19417383671419079209842154557577941014750139680919201044717851153647030176 : Int) * (23466953412141970921547785641330166160558043889423048660612900181750946207943936589526083656311531 : Int) = (111132449440158112012780829957988097205611251972996487993723833650129198211350478678668320 : Int) * 1208553850825183958369481 * 97086916715043593934131380365672977608952971273249294429049062093570140255 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G001082P03LogY ^ 2) * q11EdgeS005G001082P03LogH2) = N3.frac (111132449440158112012780829957988097205611251972996487993723833650129198211350478678668320) (23466953412141970921547785641330166160558043889423048660612900181750946207943936589526083656311531) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (23466953412141970921547785641330166160558043889423048660612900181750946207943936589526083656311531 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (23466953412141970921547785641330166160558043889423048660612900181750946207943936589526083656311531 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 23466953412141970921547785641330166160558043889423048660612900181750946207943936589526083656311531 + (111132449440158112012780829957988097205611251972996487993723833650129198211350478678668320 : Int) * 3) * (23466953412141970921547785641330166160558043889423048660612900181750946207943936589526083656311531 : Int) = (7822317915179773080674040559890885344840778502085601526534121387640815719443843741192506564105497 : Int) * 3 * 23466953412141970921547785641330166160558043889423048660612900181750946207943936589526083656311531 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G001082P03LogY ^ 2) * q11EdgeS005G001082P03LogH2)) = N3.frac (7822317915179773080674040559890885344840778502085601526534121387640815719443843741192506564105497) (23466953412141970921547785641330166160558043889423048660612900181750946207943936589526083656311531) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (23466953412141970921547785641330166160558043889423048660612900181750946207943936589526083656311531 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (23466953412141970921547785641330166160558043889423048660612900181750946207943936589526083656311531 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (7822317915179773080674040559890885344840778502085601526534121387640815719443843741192506564105497 : Int) * 23466953412141970921547785641330166160558043889423048660612900181750946207943936589526083656311531 = (7822317915179773080674040559890885344840778502085601526534121387640815719443843741192506564105497 : Int) * 23466953412141970921547785641330166160558043889423048660612900181750946207943936589526083656311531 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G001082P03LogY ^ 2) * q11EdgeS005G001082P03LogH2)) = q11EdgeS005G001082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G001082P03LogY ^ 2) 1 4 q11EdgeS005G001082P03LogH2 q11EdgeS005G001082P03LogH1 q11EdgeS005G001082P03LogH2_exact hBridge32
theorem q11EdgeS005G001082P03LogH0_exact : hsum (q11EdgeS005G001082P03LogY ^ 2) 0 6 = q11EdgeS005G001082P03LogH0 := by
  have hBridge1 : q11EdgeS005G001082P03LogY = N3.frac (-169164835) (1099342462941) := by simp only [q11EdgeS005G001082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099342462941 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099342462941 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1208553850825183958369481 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-169164835 : Int) * (-169164835 : Int) * (1208553850825183958369481 : Int) = (28616741400577225 : Int) * 1099342462941 * 1099342462941 := by decide +kernel
  have hBridge6 : (q11EdgeS005G001082P03LogY * q11EdgeS005G001082P03LogY) = N3.frac (28616741400577225) (1208553850825183958369481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082P03LogY ^ 2) = (q11EdgeS005G001082P03LogY * q11EdgeS005G001082P03LogY) := pow_two q11EdgeS005G001082P03LogY
  have hBridge8 : (q11EdgeS005G001082P03LogY ^ 2) = N3.frac (28616741400577225) (1208553850825183958369481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G001082P03LogH0 = N3.frac (28361077137228618143130072751359629146195685567283859868140774037958426268241663029957806088531326946552672315978934291236) (28361076913379369211328134532439628234194934374742461006102036118819874900761625283597408071160866280233297747037338785411) := by simp only [q11EdgeS005G001082P03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G001082P03LogH1 = N3.frac (7822317915179773080674040559890885344840778502085601526534121387640815719443843741192506564105497) (23466953412141970921547785641330166160558043889423048660612900181750946207943936589526083656311531) := by simp only [q11EdgeS005G001082P03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1208553850825183958369481 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (23466953412141970921547785641330166160558043889423048660612900181750946207943936589526083656311531 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (28361076913379369211328134532439628234194934374742461006102036118819874900761625283597408071160866280233297747037338785411 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (28616741400577225 : Int) * (7822317915179773080674040559890885344840778502085601526534121387640815719443843741192506564105497 : Int) * (28361076913379369211328134532439628234194934374742461006102036118819874900761625283597408071160866280233297747037338785411 : Int) = (223849248931801938218920000912000751192541398862038737919138551367480037746360398017370460666319374568941595505825 : Int) * 1208553850825183958369481 * 23466953412141970921547785641330166160558043889423048660612900181750946207943936589526083656311531 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G001082P03LogY ^ 2) * q11EdgeS005G001082P03LogH1) = N3.frac (223849248931801938218920000912000751192541398862038737919138551367480037746360398017370460666319374568941595505825) (28361076913379369211328134532439628234194934374742461006102036118819874900761625283597408071160866280233297747037338785411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (28361076913379369211328134532439628234194934374742461006102036118819874900761625283597408071160866280233297747037338785411 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (28361076913379369211328134532439628234194934374742461006102036118819874900761625283597408071160866280233297747037338785411 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 28361076913379369211328134532439628234194934374742461006102036118819874900761625283597408071160866280233297747037338785411 + (223849248931801938218920000912000751192541398862038737919138551367480037746360398017370460666319374568941595505825 : Int) * 1) * (28361076913379369211328134532439628234194934374742461006102036118819874900761625283597408071160866280233297747037338785411 : Int) = (28361077137228618143130072751359629146195685567283859868140774037958426268241663029957806088531326946552672315978934291236 : Int) * 1 * 28361076913379369211328134532439628234194934374742461006102036118819874900761625283597408071160866280233297747037338785411 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G001082P03LogY ^ 2) * q11EdgeS005G001082P03LogH1)) = N3.frac (28361077137228618143130072751359629146195685567283859868140774037958426268241663029957806088531326946552672315978934291236) (28361076913379369211328134532439628234194934374742461006102036118819874900761625283597408071160866280233297747037338785411) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (28361076913379369211328134532439628234194934374742461006102036118819874900761625283597408071160866280233297747037338785411 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (28361076913379369211328134532439628234194934374742461006102036118819874900761625283597408071160866280233297747037338785411 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (28361077137228618143130072751359629146195685567283859868140774037958426268241663029957806088531326946552672315978934291236 : Int) * 28361076913379369211328134532439628234194934374742461006102036118819874900761625283597408071160866280233297747037338785411 = (28361077137228618143130072751359629146195685567283859868140774037958426268241663029957806088531326946552672315978934291236 : Int) * 28361076913379369211328134532439628234194934374742461006102036118819874900761625283597408071160866280233297747037338785411 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G001082P03LogY ^ 2) * q11EdgeS005G001082P03LogH1)) = q11EdgeS005G001082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G001082P03LogY ^ 2) 0 5 q11EdgeS005G001082P03LogH1 q11EdgeS005G001082P03LogH0 q11EdgeS005G001082P03LogH1_exact hBridge32
theorem q11EdgeS005G001082P03LogP0_exact : (q11EdgeS005G001082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G001082P03LogP0 := by
  have hBridge1 : q11EdgeS005G001082P03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G001082P03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G001082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G001082P03LogP1_exact : (q11EdgeS005G001082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G001082P03LogP1 := by
  have hBridge1 : q11EdgeS005G001082P03LogP1 = N3.frac (28616741400577225) (1208553850825183958369481) := by simp only [q11EdgeS005G001082P03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G001082P03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G001082P03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G001082P03LogY = N3.frac (-169164835) (1099342462941) := by simp only [q11EdgeS005G001082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099342462941 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099342462941 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1208553850825183958369481 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-169164835 : Int) * (-169164835 : Int) * (1208553850825183958369481 : Int) = (28616741400577225 : Int) * 1099342462941 * 1099342462941 := by decide +kernel
  have hBridge8 : (q11EdgeS005G001082P03LogY * q11EdgeS005G001082P03LogY) = N3.frac (28616741400577225) (1208553850825183958369481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082P03LogY ^ 2) = (q11EdgeS005G001082P03LogY * q11EdgeS005G001082P03LogY) := pow_two q11EdgeS005G001082P03LogY
  have hBridge10 : (q11EdgeS005G001082P03LogY ^ 2) = N3.frac (28616741400577225) (1208553850825183958369481) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1208553850825183958369481 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1208553850825183958369481 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (28616741400577225 : Int) * (1208553850825183958369481 : Int) = (28616741400577225 : Int) * 1 * 1208553850825183958369481 := by decide +kernel
  have hBridge15 : (q11EdgeS005G001082P03LogP0 * (q11EdgeS005G001082P03LogY ^ 2)) = N3.frac (28616741400577225) (1208553850825183958369481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1208553850825183958369481 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1208553850825183958369481 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (28616741400577225 : Int) * 1208553850825183958369481 = (28616741400577225 : Int) * 1208553850825183958369481 := by decide +kernel
  have hBridge19 : (q11EdgeS005G001082P03LogP0 * (q11EdgeS005G001082P03LogY ^ 2)) = q11EdgeS005G001082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082P03LogY ^ 2) 0 q11EdgeS005G001082P03LogP0 q11EdgeS005G001082P03LogP1 q11EdgeS005G001082P03LogP0_exact hBridge19
theorem q11EdgeS005G001082P03LogP2_exact : (q11EdgeS005G001082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G001082P03LogP2 := by
  have hBridge1 : q11EdgeS005G001082P03LogP2 = N3.frac (818917888387510557109563188700625) (1460602410344381000372280535254025352108112209361) := by simp only [q11EdgeS005G001082P03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G001082P03LogP1 = N3.frac (28616741400577225) (1208553850825183958369481) := by simp only [q11EdgeS005G001082P03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G001082P03LogY = N3.frac (-169164835) (1099342462941) := by simp only [q11EdgeS005G001082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099342462941 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099342462941 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1208553850825183958369481 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-169164835 : Int) * (-169164835 : Int) * (1208553850825183958369481 : Int) = (28616741400577225 : Int) * 1099342462941 * 1099342462941 := by decide +kernel
  have hBridge8 : (q11EdgeS005G001082P03LogY * q11EdgeS005G001082P03LogY) = N3.frac (28616741400577225) (1208553850825183958369481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082P03LogY ^ 2) = (q11EdgeS005G001082P03LogY * q11EdgeS005G001082P03LogY) := pow_two q11EdgeS005G001082P03LogY
  have hBridge10 : (q11EdgeS005G001082P03LogY ^ 2) = N3.frac (28616741400577225) (1208553850825183958369481) := hBridge9.trans hBridge8
  have hInt11 : (1208553850825183958369481 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1208553850825183958369481 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1460602410344381000372280535254025352108112209361 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (28616741400577225 : Int) * (28616741400577225 : Int) * (1460602410344381000372280535254025352108112209361 : Int) = (818917888387510557109563188700625 : Int) * 1208553850825183958369481 * 1208553850825183958369481 := by decide +kernel
  have hBridge15 : (q11EdgeS005G001082P03LogP1 * (q11EdgeS005G001082P03LogY ^ 2)) = N3.frac (818917888387510557109563188700625) (1460602410344381000372280535254025352108112209361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1460602410344381000372280535254025352108112209361 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1460602410344381000372280535254025352108112209361 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (818917888387510557109563188700625 : Int) * 1460602410344381000372280535254025352108112209361 = (818917888387510557109563188700625 : Int) * 1460602410344381000372280535254025352108112209361 := by decide +kernel
  have hBridge19 : (q11EdgeS005G001082P03LogP1 * (q11EdgeS005G001082P03LogY ^ 2)) = q11EdgeS005G001082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082P03LogY ^ 2) 1 q11EdgeS005G001082P03LogP1 q11EdgeS005G001082P03LogP2 q11EdgeS005G001082P03LogP1_exact hBridge19
theorem q11EdgeS005G001082P03LogP3_exact : (q11EdgeS005G001082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G001082P03LogP3 := by
  have hBridge1 : q11EdgeS005G001082P03LogP3 = N3.frac (23434761440292152480698782019332755254972718265625) (1765216667546247162438752370284963229253690386786350807800892038064911641) := by simp only [q11EdgeS005G001082P03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G001082P03LogP2 = N3.frac (818917888387510557109563188700625) (1460602410344381000372280535254025352108112209361) := by simp only [q11EdgeS005G001082P03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G001082P03LogY = N3.frac (-169164835) (1099342462941) := by simp only [q11EdgeS005G001082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099342462941 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099342462941 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1208553850825183958369481 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-169164835 : Int) * (-169164835 : Int) * (1208553850825183958369481 : Int) = (28616741400577225 : Int) * 1099342462941 * 1099342462941 := by decide +kernel
  have hBridge8 : (q11EdgeS005G001082P03LogY * q11EdgeS005G001082P03LogY) = N3.frac (28616741400577225) (1208553850825183958369481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082P03LogY ^ 2) = (q11EdgeS005G001082P03LogY * q11EdgeS005G001082P03LogY) := pow_two q11EdgeS005G001082P03LogY
  have hBridge10 : (q11EdgeS005G001082P03LogY ^ 2) = N3.frac (28616741400577225) (1208553850825183958369481) := hBridge9.trans hBridge8
  have hInt11 : (1460602410344381000372280535254025352108112209361 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1208553850825183958369481 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1765216667546247162438752370284963229253690386786350807800892038064911641 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (818917888387510557109563188700625 : Int) * (28616741400577225 : Int) * (1765216667546247162438752370284963229253690386786350807800892038064911641 : Int) = (23434761440292152480698782019332755254972718265625 : Int) * 1460602410344381000372280535254025352108112209361 * 1208553850825183958369481 := by decide +kernel
  have hBridge15 : (q11EdgeS005G001082P03LogP2 * (q11EdgeS005G001082P03LogY ^ 2)) = N3.frac (23434761440292152480698782019332755254972718265625) (1765216667546247162438752370284963229253690386786350807800892038064911641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1765216667546247162438752370284963229253690386786350807800892038064911641 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1765216667546247162438752370284963229253690386786350807800892038064911641 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (23434761440292152480698782019332755254972718265625 : Int) * 1765216667546247162438752370284963229253690386786350807800892038064911641 = (23434761440292152480698782019332755254972718265625 : Int) * 1765216667546247162438752370284963229253690386786350807800892038064911641 := by decide +kernel
  have hBridge19 : (q11EdgeS005G001082P03LogP2 * (q11EdgeS005G001082P03LogY ^ 2)) = q11EdgeS005G001082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082P03LogY ^ 2) 2 q11EdgeS005G001082P03LogP2 q11EdgeS005G001082P03LogP3 q11EdgeS005G001082P03LogP2_exact hBridge19
theorem q11EdgeS005G001082P03LogP4_exact : (q11EdgeS005G001082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G001082P03LogP4 := by
  have hBridge1 : q11EdgeS005G001082P03LogP4 = N3.frac (670626507921059198161898174057886612132154692314498761675875390625) (2133359401103815538322525967393651469141640353583913514601172743795540564358539689956916696028321) := by simp only [q11EdgeS005G001082P03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G001082P03LogP3 = N3.frac (23434761440292152480698782019332755254972718265625) (1765216667546247162438752370284963229253690386786350807800892038064911641) := by simp only [q11EdgeS005G001082P03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G001082P03LogY = N3.frac (-169164835) (1099342462941) := by simp only [q11EdgeS005G001082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099342462941 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099342462941 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1208553850825183958369481 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-169164835 : Int) * (-169164835 : Int) * (1208553850825183958369481 : Int) = (28616741400577225 : Int) * 1099342462941 * 1099342462941 := by decide +kernel
  have hBridge8 : (q11EdgeS005G001082P03LogY * q11EdgeS005G001082P03LogY) = N3.frac (28616741400577225) (1208553850825183958369481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082P03LogY ^ 2) = (q11EdgeS005G001082P03LogY * q11EdgeS005G001082P03LogY) := pow_two q11EdgeS005G001082P03LogY
  have hBridge10 : (q11EdgeS005G001082P03LogY ^ 2) = N3.frac (28616741400577225) (1208553850825183958369481) := hBridge9.trans hBridge8
  have hInt11 : (1765216667546247162438752370284963229253690386786350807800892038064911641 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1208553850825183958369481 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2133359401103815538322525967393651469141640353583913514601172743795540564358539689956916696028321 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (23434761440292152480698782019332755254972718265625 : Int) * (28616741400577225 : Int) * (2133359401103815538322525967393651469141640353583913514601172743795540564358539689956916696028321 : Int) = (670626507921059198161898174057886612132154692314498761675875390625 : Int) * 1765216667546247162438752370284963229253690386786350807800892038064911641 * 1208553850825183958369481 := by decide +kernel
  have hBridge15 : (q11EdgeS005G001082P03LogP3 * (q11EdgeS005G001082P03LogY ^ 2)) = N3.frac (670626507921059198161898174057886612132154692314498761675875390625) (2133359401103815538322525967393651469141640353583913514601172743795540564358539689956916696028321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2133359401103815538322525967393651469141640353583913514601172743795540564358539689956916696028321 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2133359401103815538322525967393651469141640353583913514601172743795540564358539689956916696028321 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (670626507921059198161898174057886612132154692314498761675875390625 : Int) * 2133359401103815538322525967393651469141640353583913514601172743795540564358539689956916696028321 = (670626507921059198161898174057886612132154692314498761675875390625 : Int) * 2133359401103815538322525967393651469141640353583913514601172743795540564358539689956916696028321 := by decide +kernel
  have hBridge19 : (q11EdgeS005G001082P03LogP3 * (q11EdgeS005G001082P03LogY ^ 2)) = q11EdgeS005G001082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082P03LogY ^ 2) 3 q11EdgeS005G001082P03LogP3 q11EdgeS005G001082P03LogP4 q11EdgeS005G001082P03LogP3_exact hBridge19
theorem q11EdgeS005G001082P03LogP5_exact : (q11EdgeS005G001082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G001082P03LogP5 := by
  have hBridge1 : q11EdgeS005G001082P03LogP5 = N3.frac (19191145353549105073925128775805731483428537054448561525769993219847966547353515625) (2578279719398124473757103139312693475835903124976587364191094192619988627341965934872491642832806025475754340639758071401) := by simp only [q11EdgeS005G001082P03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G001082P03LogP4 = N3.frac (670626507921059198161898174057886612132154692314498761675875390625) (2133359401103815538322525967393651469141640353583913514601172743795540564358539689956916696028321) := by simp only [q11EdgeS005G001082P03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G001082P03LogY = N3.frac (-169164835) (1099342462941) := by simp only [q11EdgeS005G001082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099342462941 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099342462941 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1208553850825183958369481 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-169164835 : Int) * (-169164835 : Int) * (1208553850825183958369481 : Int) = (28616741400577225 : Int) * 1099342462941 * 1099342462941 := by decide +kernel
  have hBridge8 : (q11EdgeS005G001082P03LogY * q11EdgeS005G001082P03LogY) = N3.frac (28616741400577225) (1208553850825183958369481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082P03LogY ^ 2) = (q11EdgeS005G001082P03LogY * q11EdgeS005G001082P03LogY) := pow_two q11EdgeS005G001082P03LogY
  have hBridge10 : (q11EdgeS005G001082P03LogY ^ 2) = N3.frac (28616741400577225) (1208553850825183958369481) := hBridge9.trans hBridge8
  have hInt11 : (2133359401103815538322525967393651469141640353583913514601172743795540564358539689956916696028321 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1208553850825183958369481 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2578279719398124473757103139312693475835903124976587364191094192619988627341965934872491642832806025475754340639758071401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (670626507921059198161898174057886612132154692314498761675875390625 : Int) * (28616741400577225 : Int) * (2578279719398124473757103139312693475835903124976587364191094192619988627341965934872491642832806025475754340639758071401 : Int) = (19191145353549105073925128775805731483428537054448561525769993219847966547353515625 : Int) * 2133359401103815538322525967393651469141640353583913514601172743795540564358539689956916696028321 * 1208553850825183958369481 := by decide +kernel
  have hBridge15 : (q11EdgeS005G001082P03LogP4 * (q11EdgeS005G001082P03LogY ^ 2)) = N3.frac (19191145353549105073925128775805731483428537054448561525769993219847966547353515625) (2578279719398124473757103139312693475835903124976587364191094192619988627341965934872491642832806025475754340639758071401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2578279719398124473757103139312693475835903124976587364191094192619988627341965934872491642832806025475754340639758071401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2578279719398124473757103139312693475835903124976587364191094192619988627341965934872491642832806025475754340639758071401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (19191145353549105073925128775805731483428537054448561525769993219847966547353515625 : Int) * 2578279719398124473757103139312693475835903124976587364191094192619988627341965934872491642832806025475754340639758071401 = (19191145353549105073925128775805731483428537054448561525769993219847966547353515625 : Int) * 2578279719398124473757103139312693475835903124976587364191094192619988627341965934872491642832806025475754340639758071401 := by decide +kernel
  have hBridge19 : (q11EdgeS005G001082P03LogP4 * (q11EdgeS005G001082P03LogY ^ 2)) = q11EdgeS005G001082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082P03LogY ^ 2) 4 q11EdgeS005G001082P03LogP4 q11EdgeS005G001082P03LogP5 q11EdgeS005G001082P03LogP4_exact hBridge19
theorem q11EdgeS005G001082P03LogP6_exact : (q11EdgeS005G001082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G001082P03LogP6 := by
  have hBridge1 : q11EdgeS005G001082P03LogP6 = N3.frac (549188043763403920978645675315227626956727293622994242086203402778855190337793153511780508056640625) (3115989883383078080175070063897933981891884716964927016172573363238997892656014475967455521696602423129241283068230883203856450905042237137312881) := by simp only [q11EdgeS005G001082P03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G001082P03LogP5 = N3.frac (19191145353549105073925128775805731483428537054448561525769993219847966547353515625) (2578279719398124473757103139312693475835903124976587364191094192619988627341965934872491642832806025475754340639758071401) := by simp only [q11EdgeS005G001082P03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G001082P03LogY = N3.frac (-169164835) (1099342462941) := by simp only [q11EdgeS005G001082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099342462941 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099342462941 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1208553850825183958369481 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-169164835 : Int) * (-169164835 : Int) * (1208553850825183958369481 : Int) = (28616741400577225 : Int) * 1099342462941 * 1099342462941 := by decide +kernel
  have hBridge8 : (q11EdgeS005G001082P03LogY * q11EdgeS005G001082P03LogY) = N3.frac (28616741400577225) (1208553850825183958369481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082P03LogY ^ 2) = (q11EdgeS005G001082P03LogY * q11EdgeS005G001082P03LogY) := pow_two q11EdgeS005G001082P03LogY
  have hBridge10 : (q11EdgeS005G001082P03LogY ^ 2) = N3.frac (28616741400577225) (1208553850825183958369481) := hBridge9.trans hBridge8
  have hInt11 : (2578279719398124473757103139312693475835903124976587364191094192619988627341965934872491642832806025475754340639758071401 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1208553850825183958369481 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3115989883383078080175070063897933981891884716964927016172573363238997892656014475967455521696602423129241283068230883203856450905042237137312881 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (19191145353549105073925128775805731483428537054448561525769993219847966547353515625 : Int) * (28616741400577225 : Int) * (3115989883383078080175070063897933981891884716964927016172573363238997892656014475967455521696602423129241283068230883203856450905042237137312881 : Int) = (549188043763403920978645675315227626956727293622994242086203402778855190337793153511780508056640625 : Int) * 2578279719398124473757103139312693475835903124976587364191094192619988627341965934872491642832806025475754340639758071401 * 1208553850825183958369481 := by decide +kernel
  have hBridge15 : (q11EdgeS005G001082P03LogP5 * (q11EdgeS005G001082P03LogY ^ 2)) = N3.frac (549188043763403920978645675315227626956727293622994242086203402778855190337793153511780508056640625) (3115989883383078080175070063897933981891884716964927016172573363238997892656014475967455521696602423129241283068230883203856450905042237137312881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3115989883383078080175070063897933981891884716964927016172573363238997892656014475967455521696602423129241283068230883203856450905042237137312881 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3115989883383078080175070063897933981891884716964927016172573363238997892656014475967455521696602423129241283068230883203856450905042237137312881 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549188043763403920978645675315227626956727293622994242086203402778855190337793153511780508056640625 : Int) * 3115989883383078080175070063897933981891884716964927016172573363238997892656014475967455521696602423129241283068230883203856450905042237137312881 = (549188043763403920978645675315227626956727293622994242086203402778855190337793153511780508056640625 : Int) * 3115989883383078080175070063897933981891884716964927016172573363238997892656014475967455521696602423129241283068230883203856450905042237137312881 := by decide +kernel
  have hBridge19 : (q11EdgeS005G001082P03LogP5 * (q11EdgeS005G001082P03LogY ^ 2)) = q11EdgeS005G001082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082P03LogY ^ 2) 5 q11EdgeS005G001082P03LogP5 q11EdgeS005G001082P03LogP6 q11EdgeS005G001082P03LogP5_exact hBridge19
def q11EdgeS005G001082P03LogPositive : QI := ⟨((761785003051 : Rat) / 1099511627776), ((761785003053 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G001082P03LogPositive_exact : logPos q11EdgeS005G001082P03LogArgument q11EdgeS005G001082P03LogK = q11EdgeS005G001082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G001082P03LogArgument q11EdgeS005G001082P03LogK q11EdgeS005G001082P03LogDown q11EdgeS005G001082P03LogUp q11EdgeS005G001082P03LogY q11EdgeS005G001082P03LogH0 q11EdgeS005G001082P03LogP6 q11EdgeS005G001082P03LogPositive
    q11EdgeS005G001082P03LogDown_exact q11EdgeS005G001082P03LogUp_exact q11EdgeS005G001082P03LogY_exact q11EdgeS005G001082P03LogH0_exact q11EdgeS005G001082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G001082P03LogDown = N3.frac (549586649053) (549755813888) := by simp only [q11EdgeS005G001082P03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G001082P03LogUp = N3.frac (1099173298107) (1099511627776) := by simp only [q11EdgeS005G001082P03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G001082P03LogY = N3.frac (-169164835) (1099342462941) := by simp only [q11EdgeS005G001082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G001082P03LogH0 = N3.frac (28361077137228618143130072751359629146195685567283859868140774037958426268241663029957806088531326946552672315978934291236) (28361076913379369211328134532439628234194934374742461006102036118819874900761625283597408071160866280233297747037338785411) := by simp only [q11EdgeS005G001082P03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G001082P03LogP6 = N3.frac (549188043763403920978645675315227626956727293622994242086203402778855190337793153511780508056640625) (3115989883383078080175070063897933981891884716964927016172573363238997892656014475967455521696602423129241283068230883203856450905042237137312881) := by simp only [q11EdgeS005G001082P03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (549586649053 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G001082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1099342462941 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-169164835 : Int) * 1 < (0 : Int) * 1099342462941 := by decide +kernel
  have hBridge16 : q11EdgeS005G001082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G001082P03LogY) = N3.frac (169164835) (1099342462941) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-169164835) (1099342462941))
  have hInt18 : (1099342462941 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (28361076913379369211328134532439628234194934374742461006102036118819874900761625283597408071160866280233297747037338785411 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (31178536145613609864278456134619174364370261911835240945019865216818381795744793096008112197633818929526830649306614406243954218953751 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-169164835 : Int) * (28361077137228618143130072751359629146195685567283859868140774037958426268241663029957806088531326946552672315978934291236 : Int) * (31178536145613609864278456134619174364370261911835240945019865216818381795744793096008112197633818929526830649306614406243954218953751 : Int) = (-4797696934341551545460605140521747690177384026701455552757155796903520916526766666588412323928397315244636631141644282852779886060 : Int) * 1099342462941 * 28361076913379369211328134532439628234194934374742461006102036118819874900761625283597408071160866280233297747037338785411 := by decide +kernel
  have hBridge22 : (q11EdgeS005G001082P03LogY * q11EdgeS005G001082P03LogH0) = N3.frac (-4797696934341551545460605140521747690177384026701455552757155796903520916526766666588412323928397315244636631141644282852779886060) (31178536145613609864278456134619174364370261911835240945019865216818381795744793096008112197633818929526830649306614406243954218953751) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (31178536145613609864278456134619174364370261911835240945019865216818381795744793096008112197633818929526830649306614406243954218953751 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (31178536145613609864278456134619174364370261911835240945019865216818381795744793096008112197633818929526830649306614406243954218953751 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-4797696934341551545460605140521747690177384026701455552757155796903520916526766666588412323928397315244636631141644282852779886060 : Int) * (31178536145613609864278456134619174364370261911835240945019865216818381795744793096008112197633818929526830649306614406243954218953751 : Int) = (-9595393868683103090921210281043495380354768053402911105514311593807041833053533333176824647856794630489273262283288565705559772120 : Int) * 1 * 31178536145613609864278456134619174364370261911835240945019865216818381795744793096008112197633818929526830649306614406243954218953751 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G001082P03LogY * q11EdgeS005G001082P03LogH0)) = N3.frac (-9595393868683103090921210281043495380354768053402911105514311593807041833053533333176824647856794630489273262283288565705559772120) (31178536145613609864278456134619174364370261911835240945019865216818381795744793096008112197633818929526830649306614406243954218953751) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1099342462941 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (3115989883383078080175070063897933981891884716964927016172573363238997892656014475967455521696602423129241283068230883203856450905042237137312881 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3425539992897592426061371388512792990494443839528659552273466940237171772533171690107012006982812970794568736484883900492967259727360181490166119809064443021 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (169164835 : Int) * (549188043763403920978645675315227626956727293622994242086203402778855190337793153511780508056640625 : Int) * (3425539992897592426061371388512792990494443839528659552273466940237171772533171690107012006982812970794568736484883900492967259727360181490166119809064443021 : Int) = (92903304807209003330705634188164054501576324765730373168462654407523579762386373077950020201617781982421875 : Int) * 1099342462941 * 3115989883383078080175070063897933981891884716964927016172573363238997892656014475967455521696602423129241283068230883203856450905042237137312881 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G001082P03LogY) * q11EdgeS005G001082P03LogP6) = N3.frac (92903304807209003330705634188164054501576324765730373168462654407523579762386373077950020201617781982421875) (3425539992897592426061371388512792990494443839528659552273466940237171772533171690107012006982812970794568736484883900492967259727360181490166119809064443021) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1099342462941 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1099342462941 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (1208553850825183958369481 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-169164835 : Int) * (-169164835 : Int) * (1208553850825183958369481 : Int) = (28616741400577225 : Int) * 1099342462941 * 1099342462941 := by decide +kernel
  have hBridge37 : (q11EdgeS005G001082P03LogY * q11EdgeS005G001082P03LogY) = N3.frac (28616741400577225) (1208553850825183958369481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G001082P03LogY ^ 2) = (q11EdgeS005G001082P03LogY * q11EdgeS005G001082P03LogY) := pow_two q11EdgeS005G001082P03LogY
  have hBridge39 : (q11EdgeS005G001082P03LogY ^ 2) = N3.frac (28616741400577225) (1208553850825183958369481) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1208553850825183958369481 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1208553850825183958369481 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 1208553850825183958369481 - (28616741400577225 : Int) * 1) * (1208553850825183958369481 : Int) = (1208553822208442557792256 : Int) * 1 * 1208553850825183958369481 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G001082P03LogY ^ 2)) = N3.frac (1208553822208442557792256) (1208553850825183958369481) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3425539992897592426061371388512792990494443839528659552273466940237171772533171690107012006982812970794568736484883900492967259727360181490166119809064443021 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (1208553850825183958369481 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (3425539911785946414463694267313020922353659102346958470115983852747699251893566752372979747253875947456753212487309520093185569314288027137199083352066359296 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (1208553822208442557792256 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (92903304807209003330705634188164054501576324765730373168462654407523579762386373077950020201617781982421875 : Int) * 1208553850825183958369481 * (3425539911785946414463694267313020922353659102346958470115983852747699251893566752372979747253875947456753212487309520093185569314288027137199083352066359296 : Int) = (92903304807209003330705634188164054501576324765730373168462654407523579762386373077950020201617781982421875 : Int) * 3425539992897592426061371388512792990494443839528659552273466940237171772533171690107012006982812970794568736484883900492967259727360181490166119809064443021 * (1208553822208442557792256 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G001082P03LogY) * q11EdgeS005G001082P03LogP6) / ((1 : Rat) - (q11EdgeS005G001082P03LogY ^ 2))) = N3.frac (92903304807209003330705634188164054501576324765730373168462654407523579762386373077950020201617781982421875) (3425539911785946414463694267313020922353659102346958470115983852747699251893566752372979747253875947456753212487309520093185569314288027137199083352066359296) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (3425539911785946414463694267313020922353659102346958470115983852747699251893566752372979747253875947456753212487309520093185569314288027137199083352066359296 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (1712769955892973207231847133656510461176829551173479235057991926373849625946783376186489873626937973728376606243654760046592784657144013568599541676033179648 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (92903304807209003330705634188164054501576324765730373168462654407523579762386373077950020201617781982421875 : Int) * (1712769955892973207231847133656510461176829551173479235057991926373849625946783376186489873626937973728376606243654760046592784657144013568599541676033179648 : Int) = (92903304807209003330705634188164054501576324765730373168462654407523579762386373077950020201617781982421875 : Int) * 1 * 3425539911785946414463694267313020922353659102346958470115983852747699251893566752372979747253875947456753212487309520093185569314288027137199083352066359296 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G001082P03LogY) * q11EdgeS005G001082P03LogP6) / ((1 : Rat) - (q11EdgeS005G001082P03LogY ^ 2)))) = N3.frac (92903304807209003330705634188164054501576324765730373168462654407523579762386373077950020201617781982421875) (1712769955892973207231847133656510461176829551173479235057991926373849625946783376186489873626937973728376606243654760046592784657144013568599541676033179648) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G001082P03LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G001082P03LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G001082P03LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G001082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((1099173298107 : Int) * 549755813888 - (549586649053 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge71 : (q11EdgeS005G001082P03LogUp - q11EdgeS005G001082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1099173298106 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (549586649053 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 549755813888 * (1099173298106 : Int) = (1 : Int) * 1099511627776 * (549586649053 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G001082P03LogUp - q11EdgeS005G001082P03LogDown) / q11EdgeS005G001082P03LogDown) = N3.frac (1) (1099173298106) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (31178536145613609864278456134619174364370261911835240945019865216818381795744793096008112197633818929526830649306614406243954218953751 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (1712769955892973207231847133656510461176829551173479235057991926373849625946783376186489873626937973728376606243654760046592784657144013568599541676033179648 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (18840469514822705279550318470221615072945125062908271585637911190112345885414617138051388609896317711012142668680202360512520631228584149254594958436364976128 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-9595393868683103090921210281043495380354768053402911105514311593807041833053533333176824647856794630489273262283288565705559772120 : Int) * 1712769955892973207231847133656510461176829551173479235057991926373849625946783376186489873626937973728376606243654760046592784657144013568599541676033179648 - (92903304807209003330705634188164054501576324765730373168462654407523579762386373077950020201617781982421875 : Int) * 31178536145613609864278456134619174364370261911835240945019865216818381795744793096008112197633818929526830649306614406243954218953751) * (18840469514822705279550318470221615072945125062908271585637911190112345885414617138051388609896317711012142668680202360512520631228584149254594958436364976128 : Int) = (-5798274967796209394182639390907215784541683913312345962252863543331906269754287224900383657588485918101150279457941282109911300824006970502122638636991985 : Int) * 31178536145613609864278456134619174364370261911835240945019865216818381795744793096008112197633818929526830649306614406243954218953751 * 1712769955892973207231847133656510461176829551173479235057991926373849625946783376186489873626937973728376606243654760046592784657144013568599541676033179648 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G001082P03LogY * q11EdgeS005G001082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G001082P03LogY) * q11EdgeS005G001082P03LogP6) / ((1 : Rat) - (q11EdgeS005G001082P03LogY ^ 2))))) = N3.frac (-5798274967796209394182639390907215784541683913312345962252863543331906269754287224900383657588485918101150279457941282109911300824006970502122638636991985) (18840469514822705279550318470221615072945125062908271585637911190112345885414617138051388609896317711012142668680202360512520631228584149254594958436364976128) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G001082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (18840469514822705279550318470221615072945125062908271585637911190112345885414617138051388609896317711012142668680202360512520631228584149254594958436364976128 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (8983835942660668029570731387244041000816881686643729965990977854782269423205669945741361908863219123369284948673344784027347865690509867312715033739264000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-5798274967796209394182639390907215784541683913312345962252863543331906269754287224900383657588485918101150279457941282109911300824006970502122638636991985 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 18840469514822705279550318470221615072945125062908271585637911190112345885414617138051388609896317711012142668680202360512520631228584149254594958436364976128) * (8983835942660668029570731387244041000816881686643729965990977854782269423205669945741361908863219123369284948673344784027347865690509867312715033739264000000000000000000000 : Int) = (6224355721310216277664274145126305487395285797486595049433101416531645737678058119104053948915929807409726913097157507703195164063666429058983411385027162828230457354895963 : Int) * 18840469514822705279550318470221615072945125062908271585637911190112345885414617138051388609896317711012142668680202360512520631228584149254594958436364976128 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G001082P03LogY * q11EdgeS005G001082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G001082P03LogY) * q11EdgeS005G001082P03LogP6) / ((1 : Rat) - (q11EdgeS005G001082P03LogY ^ 2))))) + ((q11EdgeS005G001082P03LogK : Rat) * L2.lo)) = N3.frac (6224355721310216277664274145126305487395285797486595049433101416531645737678058119104053948915929807409726913097157507703195164063666429058983411385027162828230457354895963) (8983835942660668029570731387244041000816881686643729965990977854782269423205669945741361908863219123369284948673344784027347865690509867312715033739264000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (31178536145613609864278456134619174364370261911835240945019865216818381795744793096008112197633818929526830649306614406243954218953751 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (1712769955892973207231847133656510461176829551173479235057991926373849625946783376186489873626937973728376606243654760046592784657144013568599541676033179648 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (6280156504940901759850106156740538357648375020969423861879303730037448628471539046017129536632105903670714222893400786837506877076194716418198319478788325376 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-9595393868683103090921210281043495380354768053402911105514311593807041833053533333176824647856794630489273262283288565705559772120 : Int) * 1712769955892973207231847133656510461176829551173479235057991926373849625946783376186489873626937973728376606243654760046592784657144013568599541676033179648 + (92903304807209003330705634188164054501576324765730373168462654407523579762386373077950020201617781982421875 : Int) * 31178536145613609864278456134619174364370261911835240945019865216818381795744793096008112197633818929526830649306614406243954218953751) * (6280156504940901759850106156740538357648375020969423861879303730037448628471539046017129536632105903670714222893400786837506877076194716418198319478788325376 : Int) = (-1932758322598736464727546463635738594847227970422824418831421823352127439204892675288568170914139236131657294164140842445803697703035508688843811674570245 : Int) * 31178536145613609864278456134619174364370261911835240945019865216818381795744793096008112197633818929526830649306614406243954218953751 * 1712769955892973207231847133656510461176829551173479235057991926373849625946783376186489873626937973728376606243654760046592784657144013568599541676033179648 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G001082P03LogY * q11EdgeS005G001082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G001082P03LogY) * q11EdgeS005G001082P03LogP6) / ((1 : Rat) - (q11EdgeS005G001082P03LogY ^ 2))))) = N3.frac (-1932758322598736464727546463635738594847227970422824418831421823352127439204892675288568170914139236131657294164140842445803697703035508688843811674570245) (6280156504940901759850106156740538357648375020969423861879303730037448628471539046017129536632105903670714222893400786837506877076194716418198319478788325376) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (6280156504940901759850106156740538357648375020969423861879303730037448628471539046017129536632105903670714222893400786837506877076194716418198319478788325376 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1099173298106 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (6280156504940901759850106156740538357648375020969423861879303730037448628471539046017129536632105903670714222893400786837506877076194716418198319478788325376 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-1932758322598736464727546463635738594847227970422824418831421823352127439204892675288568170914139236131657294164140842445803697703035508688843811674570245 : Int) * 1099173298106 + (1 : Int) * 6280156504940901759850106156740538357648375020969423861879303730037448628471539046017129536632105903670714222893400786837506877076194716418198319478788325376) * (6280156504940901759850106156740538357648375020969423861879303730037448628471539046017129536632105903670714222893400786837506877076194716418198319478788325376 : Int) = (-1932758316885209293204800939600369304796671071884504950189851894855468018338208985288967603036104887778123816365592942998236595780891868448733566062738949 : Int) * 6280156504940901759850106156740538357648375020969423861879303730037448628471539046017129536632105903670714222893400786837506877076194716418198319478788325376 * 1099173298106 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G001082P03LogY * q11EdgeS005G001082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G001082P03LogY) * q11EdgeS005G001082P03LogP6) / ((1 : Rat) - (q11EdgeS005G001082P03LogY ^ 2))))) + ((q11EdgeS005G001082P03LogUp - q11EdgeS005G001082P03LogDown) / q11EdgeS005G001082P03LogDown)) = N3.frac (-1932758316885209293204800939600369304796671071884504950189851894855468018338208985288967603036104887778123816365592942998236595780891868448733566062738949) (6280156504940901759850106156740538357648375020969423861879303730037448628471539046017129536632105903670714222893400786837506877076194716418198319478788325376) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G001082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (6280156504940901759850106156740538357648375020969423861879303730037448628471539046017129536632105903670714222893400786837506877076194716418198319478788325376 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (2994611980886889343190243795748013666938960562214576655330325951594089807735223315247120636287739707789761649557781594675782621896836622437571677913088000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-1932758316885209293204800939600369304796671071884504950189851894855468018338208985288967603036104887778123816365592942998236595780891868448733566062738949 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 6280156504940901759850106156740538357648375020969423861879303730037448628471539046017129536632105903670714222893400786837506877076194716418198319478788325376) * (2994611980886889343190243795748013666938960562214576655330325951594089807735223315247120636287739707789761649557781594675782621896836622437571677913088000000000000000000000 : Int) = (2074785240439463181284204571737742522343270045906462387608425765801087649005793334969592217415306538877764031520809736531400440357304845294884621576406136173693935880847159 : Int) * 6280156504940901759850106156740538357648375020969423861879303730037448628471539046017129536632105903670714222893400786837506877076194716418198319478788325376 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G001082P03LogY * q11EdgeS005G001082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G001082P03LogY) * q11EdgeS005G001082P03LogP6) / ((1 : Rat) - (q11EdgeS005G001082P03LogY ^ 2))))) + ((q11EdgeS005G001082P03LogUp - q11EdgeS005G001082P03LogDown) / q11EdgeS005G001082P03LogDown)) + ((q11EdgeS005G001082P03LogK : Rat) * L2.hi)) = N3.frac (2074785240439463181284204571737742522343270045906462387608425765801087649005793334969592217415306538877764031520809736531400440357304845294884621576406136173693935880847159) (2994611980886889343190243795748013666938960562214576655330325951594089807735223315247120636287739707789761649557781594675782621896836622437571677913088000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (8983835942660668029570731387244041000816881686643729965990977854782269423205669945741361908863219123369284948673344784027347865690509867312715033739264000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (761785003051 : Int) * 8983835942660668029570731387244041000816881686643729965990977854782269423205669945741361908863219123369284948673344784027347865690509867312715033739264000000000000000000000 ≤ (6224355721310216277664274145126305487395285797486595049433101416531645737678058119104053948915929807409726913097157507703195164063666429058983411385027162828230457354895963 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (6224355721310216277664274145126305487395285797486595049433101416531645737678058119104053948915929807409726913097157507703195164063666429058983411385027162828230457354895963 : Int) * 1099511627776 < ((761785003051 : Int)+1) * 8983835942660668029570731387244041000816881686643729965990977854782269423205669945741361908863219123369284948673344784027347865690509867312715033739264000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G001082P03LogY * q11EdgeS005G001082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G001082P03LogY) * q11EdgeS005G001082P03LogP6) / ((1 : Rat) - (q11EdgeS005G001082P03LogY ^ 2))))) + ((q11EdgeS005G001082P03LogK : Rat) * L2.lo))) = N3.frac (761785003051) 1099511627776 := root129_rdn_cert (761785003051 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2994611980886889343190243795748013666938960562214576655330325951594089807735223315247120636287739707789761649557781594675782621896836622437571677913088000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((761785003053 : Int)-1) * 2994611980886889343190243795748013666938960562214576655330325951594089807735223315247120636287739707789761649557781594675782621896836622437571677913088000000000000000000000 < (2074785240439463181284204571737742522343270045906462387608425765801087649005793334969592217415306538877764031520809736531400440357304845294884621576406136173693935880847159 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (2074785240439463181284204571737742522343270045906462387608425765801087649005793334969592217415306538877764031520809736531400440357304845294884621576406136173693935880847159 : Int) * 1099511627776 ≤ (761785003053 : Int) * 2994611980886889343190243795748013666938960562214576655330325951594089807735223315247120636287739707789761649557781594675782621896836622437571677913088000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G001082P03LogY * q11EdgeS005G001082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G001082P03LogY) * q11EdgeS005G001082P03LogP6) / ((1 : Rat) - (q11EdgeS005G001082P03LogY ^ 2))))) + ((q11EdgeS005G001082P03LogUp - q11EdgeS005G001082P03LogDown) / q11EdgeS005G001082P03LogDown)) + ((q11EdgeS005G001082P03LogK : Rat) * L2.hi))) = N3.frac (761785003053) 1099511627776 := root129_rup_cert (761785003053 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G001082P03LogPositive.lo = N3.frac (761785003051) (1099511627776) := by simp only [q11EdgeS005G001082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G001082P03LogPositive.hi = N3.frac (761785003053) (1099511627776) := by simp only [q11EdgeS005G001082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (761785003051 : Int) * 1099511627776 = (761785003051 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G001082P03LogY * q11EdgeS005G001082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G001082P03LogY) * q11EdgeS005G001082P03LogP6) / ((1 : Rat) - (q11EdgeS005G001082P03LogY ^ 2))))) + ((q11EdgeS005G001082P03LogK : Rat) * L2.lo))) = q11EdgeS005G001082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (761785003053 : Int) * 1099511627776 = (761785003053 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G001082P03LogY * q11EdgeS005G001082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G001082P03LogY) * q11EdgeS005G001082P03LogP6) / ((1 : Rat) - (q11EdgeS005G001082P03LogY ^ 2))))) + ((q11EdgeS005G001082P03LogUp - q11EdgeS005G001082P03LogDown) / q11EdgeS005G001082P03LogDown)) + ((q11EdgeS005G001082P03LogK : Rat) * L2.hi))) = q11EdgeS005G001082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G001082P03LogValue : QI := ⟨((761785003051 : Rat) / 1099511627776), ((761785003053 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G001082P03LogValue_exact : logI q11EdgeS005G001082P03LogArgument = q11EdgeS005G001082P03LogValue := by
  refine q11LogI082_exact q11EdgeS005G001082P03LogArgument q11EdgeS005G001082P03LogK q11EdgeS005G001082P03LogPositive q11EdgeS005G001082P03LogValue q11EdgeS005G001082P03LogK_exact q11EdgeS005G001082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G001082P03LogArgument = N3.frac (7240958013328516977670960451504418170739841) (3621593403700899865335820160369443876562500) := by simp only [q11EdgeS005G001082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (3621593403700899865335820160369443876562500 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 3621593403700899865335820160369443876562500 < (7240958013328516977670960451504418170739841 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G001082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G001082P03LogPositive.lo = N3.frac (761785003051) (1099511627776) := by simp only [q11EdgeS005G001082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G001082P03LogPositive.hi = N3.frac (761785003053) (1099511627776) := by simp only [q11EdgeS005G001082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G001082P03LogValue.lo = N3.frac (761785003051) (1099511627776) := by simp only [q11EdgeS005G001082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G001082P03LogValue.hi = N3.frac (761785003053) (1099511627776) := by simp only [q11EdgeS005G001082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (761785003051 : Int) * 1099511627776 = (761785003051 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G001082P03LogPositive.lo = q11EdgeS005G001082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (761785003053 : Int) * 1099511627776 = (761785003053 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G001082P03LogPositive.hi = q11EdgeS005G001082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G001082P03AtanMagnitude : Rat := ((1720506841426900089279 : Rat) / 2069012861712500000000)
def q11EdgeS005G001082P03AtanReduced : Rat := ((1720506841426900089279 : Rat) / 2069012861712500000000)
def q11EdgeS005G001082P03AtanRatio : Rat := ((674988780570100357116 : Rat) / 13437571971130700267837)
def q11EdgeS005G001082P03AtanDown : Rat := ((55230067935 : Rat) / 1099511627776)
def q11EdgeS005G001082P03AtanUp : Rat := ((1725939623 : Rat) / 34359738368)
def q11EdgeS005G001082P03AtanIndex : Nat := 3
theorem q11EdgeS005G001082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G001082P03AtanArgument = q11EdgeS005G001082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS005G001082P03AtanArgument = N3.frac (1720506841426900089279) (2069012861712500000000) := by simp only [q11EdgeS005G001082P03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (2069012861712500000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 2069012861712500000000 ≤ (1720506841426900089279 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G001082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G001082P03AtanMagnitude = N3.frac (1720506841426900089279) (2069012861712500000000) := by simp only [q11EdgeS005G001082P03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (2069012861712500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (2069012861712500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1720506841426900089279 : Int) * 2069012861712500000000 = (1720506841426900089279 : Int) * 2069012861712500000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G001082P03AtanArgument = q11EdgeS005G001082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G001082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS005G001082P03AtanMagnitude = q11EdgeS005G001082P03AtanReduced := by
  have hBridge1 : q11EdgeS005G001082P03AtanMagnitude = N3.frac (1720506841426900089279) (2069012861712500000000) := by simp only [q11EdgeS005G001082P03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (2069012861712500000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (1720506841426900089279 : Int) * 1 ≤ (1 : Int) * 2069012861712500000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G001082P03AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G001082P03AtanReduced = N3.frac (1720506841426900089279) (2069012861712500000000) := by simp only [q11EdgeS005G001082P03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (2069012861712500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (2069012861712500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1720506841426900089279 : Int) * 2069012861712500000000 = (1720506841426900089279 : Int) * 2069012861712500000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G001082P03AtanMagnitude = q11EdgeS005G001082P03AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G001082P03AtanIndex_exact : atIdx q11EdgeS005G001082P03AtanReduced = q11EdgeS005G001082P03AtanIndex := by
  have hBridge1 : q11EdgeS005G001082P03AtanReduced = N3.frac (1720506841426900089279) (2069012861712500000000) := by simp only [q11EdgeS005G001082P03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (2069012861712500000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 2069012861712500000000 ≤ (1720506841426900089279 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G001082P03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (2069012861712500000000 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 2069012861712500000000 ≤ (1720506841426900089279 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G001082P03AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (2069012861712500000000 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 2069012861712500000000 ≤ (1720506841426900089279 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G001082P03AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G001082P03AtanIndex]
theorem q11EdgeS005G001082P03AtanRatio_exact : (q11EdgeS005G001082P03AtanReduced - (q11EdgeS005G001082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS005G001082P03AtanReduced * ((q11EdgeS005G001082P03AtanIndex : Rat) / 4)) = q11EdgeS005G001082P03AtanRatio := by
  have hBridge1 : q11EdgeS005G001082P03AtanReduced = N3.frac (1720506841426900089279) (2069012861712500000000) := by simp only [q11EdgeS005G001082P03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G001082P03AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G001082P03AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G001082P03AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G001082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2069012861712500000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2069012861712500000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((1720506841426900089279 : Int) * 4 - (3 : Int) * 2069012861712500000000) * (2069012861712500000000 : Int) = (168747195142525089279 : Int) * 2069012861712500000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G001082P03AtanReduced - ((q11EdgeS005G001082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (168747195142525089279) (2069012861712500000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2069012861712500000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (8276051446850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1720506841426900089279 : Int) * (3 : Int) * (8276051446850000000000 : Int) = (5161520524280700267837 : Int) * 2069012861712500000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G001082P03AtanReduced * ((q11EdgeS005G001082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (5161520524280700267837) (8276051446850000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (8276051446850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (8276051446850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 8276051446850000000000 + (5161520524280700267837 : Int) * 1) * (8276051446850000000000 : Int) = (13437571971130700267837 : Int) * 1 * 8276051446850000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G001082P03AtanReduced * ((q11EdgeS005G001082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (13437571971130700267837) (8276051446850000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2069012861712500000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (8276051446850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (13437571971130700267837 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (13437571971130700267837 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (168747195142525089279 : Int) * 8276051446850000000000 * (13437571971130700267837 : Int) = (674988780570100357116 : Int) * 2069012861712500000000 * (13437571971130700267837 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G001082P03AtanReduced - ((q11EdgeS005G001082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G001082P03AtanReduced * ((q11EdgeS005G001082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (674988780570100357116) (13437571971130700267837) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G001082P03AtanRatio = N3.frac (674988780570100357116) (13437571971130700267837) := by simp only [q11EdgeS005G001082P03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (13437571971130700267837 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (13437571971130700267837 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (674988780570100357116 : Int) * 13437571971130700267837 = (674988780570100357116 : Int) * 13437571971130700267837 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G001082P03AtanReduced - ((q11EdgeS005G001082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G001082P03AtanReduced * ((q11EdgeS005G001082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G001082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G001082P03AtanDown_exact : rdn q11EdgeS005G001082P03AtanRatio = q11EdgeS005G001082P03AtanDown := by
  have hBridge1 : q11EdgeS005G001082P03AtanRatio = N3.frac (674988780570100357116) (13437571971130700267837) := by simp only [q11EdgeS005G001082P03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (13437571971130700267837 : Nat) := by decide +kernel
  have hInt3 : (55230067935 : Int) * 13437571971130700267837 ≤ (674988780570100357116 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (674988780570100357116 : Int) * 1099511627776 < ((55230067935 : Int)+1) * 13437571971130700267837 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G001082P03AtanRatio) = N3.frac (55230067935) 1099511627776 := root129_rdn_cert (55230067935 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G001082P03AtanDown = N3.frac (55230067935) (1099511627776) := by simp only [q11EdgeS005G001082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (55230067935 : Int) * 1099511627776 = (55230067935 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G001082P03AtanRatio) = q11EdgeS005G001082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G001082P03AtanUp_exact : rup q11EdgeS005G001082P03AtanRatio = q11EdgeS005G001082P03AtanUp := by
  have hBridge1 : q11EdgeS005G001082P03AtanRatio = N3.frac (674988780570100357116) (13437571971130700267837) := by simp only [q11EdgeS005G001082P03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (13437571971130700267837 : Nat) := by decide +kernel
  have hInt3 : ((55230067936 : Int)-1) * 13437571971130700267837 < (674988780570100357116 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (674988780570100357116 : Int) * 1099511627776 ≤ (55230067936 : Int) * 13437571971130700267837 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G001082P03AtanRatio) = N3.frac (55230067936) 1099511627776 := root129_rup_cert (55230067936 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G001082P03AtanUp = N3.frac (1725939623) (34359738368) := by simp only [q11EdgeS005G001082P03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (55230067936 : Int) * 34359738368 = (1725939623 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G001082P03AtanRatio) = q11EdgeS005G001082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G001082P03AtanH0 : Rat := ((28380894484167177127471840425583056272331130372397578896952813272686777494679391065382884407871966418236226225588409605311 : Rat) / (11 * 2 ^ 400))
def q11EdgeS005G001082P03AtanH1 : Rat := ((23460350544202586551080590730700048608854410579461337697188084923764244116539157384694745311304451 : Rat) / (33 * 2 ^ 320))
def q11EdgeS005G001082P03AtanH2 : Rat := ((19400358331234449238893171231102269101860974031851845803537420530795300411 : Rat) / (55 * 2 ^ 240))
def q11EdgeS005G001082P03AtanH3 : Rat := ((16045033168221515784249571520874710904388624146311 : Rat) / (77 * 2 ^ 160))
def q11EdgeS005G001082P03AtanH4 : Rat := ((13270730772123978485289911 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G001082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G001082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G001082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G001082P03AtanP1 : Rat := ((3050360404104715164225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G001082P03AtanP2 : Rat := ((9304698594929881197311559959418668719850625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G001082P03AtanP3 : Rat := ((28382684166102887802135503013618773551067175525182528714343890625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G001082P03AtanP4 : Rat := ((86577415942490105375288496109812748094991856450077776171954019919230111119922312890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G001082P03AtanP5 : Rat := ((264092321480676126927161573149891732770281905168534879303510757516115766159722221119148946476083631337890625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G001082P03AtanP6 : Rat := ((805576760472747579541102350641993967274917414781791626419617319104112607566094018478311522473834287248113939873194073261962890625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G001082P03AtanH6_exact : hsum (-q11EdgeS005G001082P03AtanDown ^ 2) 6 0 = q11EdgeS005G001082P03AtanH6 := by
  have hBridge1 : q11EdgeS005G001082P03AtanDown = N3.frac (55230067935) (1099511627776) := by simp only [q11EdgeS005G001082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (55230067935 : Int) * (55230067935 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3050360404104715164225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G001082P03AtanDown * q11EdgeS005G001082P03AtanDown) = N3.frac (3050360404104715164225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082P03AtanDown ^ 2) = (q11EdgeS005G001082P03AtanDown * q11EdgeS005G001082P03AtanDown) := pow_two q11EdgeS005G001082P03AtanDown
  have hBridge8 : (q11EdgeS005G001082P03AtanDown ^ 2) = N3.frac (3050360404104715164225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G001082P03AtanDown ^ 2)) = N3.frac (-3050360404104715164225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3050360404104715164225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G001082P03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G001082P03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G001082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G001082P03AtanH5_exact : hsum (-q11EdgeS005G001082P03AtanDown ^ 2) 5 1 = q11EdgeS005G001082P03AtanH5 := by
  have hBridge1 : q11EdgeS005G001082P03AtanDown = N3.frac (55230067935) (1099511627776) := by simp only [q11EdgeS005G001082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (55230067935 : Int) * (55230067935 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3050360404104715164225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G001082P03AtanDown * q11EdgeS005G001082P03AtanDown) = N3.frac (3050360404104715164225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082P03AtanDown ^ 2) = (q11EdgeS005G001082P03AtanDown * q11EdgeS005G001082P03AtanDown) := pow_two q11EdgeS005G001082P03AtanDown
  have hBridge8 : (q11EdgeS005G001082P03AtanDown ^ 2) = N3.frac (3050360404104715164225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G001082P03AtanDown ^ 2)) = N3.frac (-3050360404104715164225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3050360404104715164225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G001082P03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G001082P03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G001082P03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G001082P03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-3050360404104715164225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G001082P03AtanDown ^ 2)) * q11EdgeS005G001082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G001082P03AtanDown ^ 2)) * q11EdgeS005G001082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G001082P03AtanDown ^ 2)) * q11EdgeS005G001082P03AtanH6)) = q11EdgeS005G001082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G001082P03AtanDown ^ 2) 5 0 q11EdgeS005G001082P03AtanH6 q11EdgeS005G001082P03AtanH5 q11EdgeS005G001082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_bebc6efa5bf5130e : q11EdgeS005G001082P03AtanH4 = N3.frac (13270730772123978485289911) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G001082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082P03AtanH4_exact : hsum (-q11EdgeS005G001082P03AtanDown ^ 2) 4 2 = q11EdgeS005G001082P03AtanH4 := by
  have hBridge1 : q11EdgeS005G001082P03AtanDown = N3.frac (55230067935) (1099511627776) := by simp only [q11EdgeS005G001082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (55230067935 : Int) * (55230067935 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3050360404104715164225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G001082P03AtanDown * q11EdgeS005G001082P03AtanDown) = N3.frac (3050360404104715164225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082P03AtanDown ^ 2) = (q11EdgeS005G001082P03AtanDown * q11EdgeS005G001082P03AtanDown) := pow_two q11EdgeS005G001082P03AtanDown
  have hBridge8 : (q11EdgeS005G001082P03AtanDown ^ 2) = N3.frac (3050360404104715164225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G001082P03AtanDown ^ 2)) = N3.frac (-3050360404104715164225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3050360404104715164225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G001082P03AtanH4 = N3.frac (13270730772123978485289911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_bebc6efa5bf5130e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G001082P03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G001082P03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3050360404104715164225 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-3050360404104715164225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G001082P03AtanDown ^ 2)) * q11EdgeS005G001082P03AtanH5) = N3.frac (-3050360404104715164225) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-3050360404104715164225 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13270730772123978485289911 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G001082P03AtanDown ^ 2)) * q11EdgeS005G001082P03AtanH5)) = N3.frac (13270730772123978485289911) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13270730772123978485289911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13270730772123978485289911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G001082P03AtanDown ^ 2)) * q11EdgeS005G001082P03AtanH5)) = q11EdgeS005G001082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G001082P03AtanDown ^ 2) 4 1 q11EdgeS005G001082P03AtanH5 q11EdgeS005G001082P03AtanH4 q11EdgeS005G001082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_14d325ccebd9b8ff : q11EdgeS005G001082P03AtanH3 = N3.frac (16045033168221515784249571520874710904388624146311) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G001082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082P03AtanH3_exact : hsum (-q11EdgeS005G001082P03AtanDown ^ 2) 3 3 = q11EdgeS005G001082P03AtanH3 := by
  have hBridge1 : q11EdgeS005G001082P03AtanDown = N3.frac (55230067935) (1099511627776) := by simp only [q11EdgeS005G001082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (55230067935 : Int) * (55230067935 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3050360404104715164225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G001082P03AtanDown * q11EdgeS005G001082P03AtanDown) = N3.frac (3050360404104715164225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082P03AtanDown ^ 2) = (q11EdgeS005G001082P03AtanDown * q11EdgeS005G001082P03AtanDown) := pow_two q11EdgeS005G001082P03AtanDown
  have hBridge8 : (q11EdgeS005G001082P03AtanDown ^ 2) = N3.frac (3050360404104715164225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G001082P03AtanDown ^ 2)) = N3.frac (-3050360404104715164225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3050360404104715164225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G001082P03AtanH3 = N3.frac (16045033168221515784249571520874710904388624146311) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_14d325ccebd9b8ff
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G001082P03AtanH4 = N3.frac (13270730772123978485289911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_bebc6efa5bf5130e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3050360404104715164225 : Int) * (13270730772123978485289911 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-4497834631202330855851662714914615975233403775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G001082P03AtanDown ^ 2)) * q11EdgeS005G001082P03AtanH4) = N3.frac (-4497834631202330855851662714914615975233403775) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-4497834631202330855851662714914615975233403775 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16045033168221515784249571520874710904388624146311 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G001082P03AtanDown ^ 2)) * q11EdgeS005G001082P03AtanH4)) = N3.frac (16045033168221515784249571520874710904388624146311) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16045033168221515784249571520874710904388624146311 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16045033168221515784249571520874710904388624146311 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G001082P03AtanDown ^ 2)) * q11EdgeS005G001082P03AtanH4)) = q11EdgeS005G001082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G001082P03AtanDown ^ 2) 3 2 q11EdgeS005G001082P03AtanH4 q11EdgeS005G001082P03AtanH3 q11EdgeS005G001082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_46d5b7cfb664163b : q11EdgeS005G001082P03AtanH2 = N3.frac (19400358331234449238893171231102269101860974031851845803537420530795300411) (((55 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G001082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082P03AtanH2_exact : hsum (-q11EdgeS005G001082P03AtanDown ^ 2) 2 4 = q11EdgeS005G001082P03AtanH2 := by
  have hBridge1 : q11EdgeS005G001082P03AtanDown = N3.frac (55230067935) (1099511627776) := by simp only [q11EdgeS005G001082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (55230067935 : Int) * (55230067935 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3050360404104715164225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G001082P03AtanDown * q11EdgeS005G001082P03AtanDown) = N3.frac (3050360404104715164225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082P03AtanDown ^ 2) = (q11EdgeS005G001082P03AtanDown * q11EdgeS005G001082P03AtanDown) := pow_two q11EdgeS005G001082P03AtanDown
  have hBridge8 : (q11EdgeS005G001082P03AtanDown ^ 2) = N3.frac (3050360404104715164225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G001082P03AtanDown ^ 2)) = N3.frac (-3050360404104715164225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3050360404104715164225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G001082P03AtanH2 = N3.frac (19400358331234449238893171231102269101860974031851845803537420530795300411) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_46d5b7cfb664163b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G001082P03AtanH3 = N3.frac (16045033168221515784249571520874710904388624146311) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_14d325ccebd9b8ff
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3050360404104715164225 : Int) * (16045033168221515784249571520874710904388624146311 : Int) * (((11 * 2 ^ 240 : Nat) : Int) : Int) = (-6991876265555677304620255413966914448269766755992547160049536684703425 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G001082P03AtanDown ^ 2)) * q11EdgeS005G001082P03AtanH3) = N3.frac (-6991876265555677304620255413966914448269766755992547160049536684703425) (((11 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 240 : Nat) : Int) + (-6991876265555677304620255413966914448269766755992547160049536684703425 : Int) * 5) * (((55 * 2 ^ 240 : Nat) : Int) : Int) = (19400358331234449238893171231102269101860974031851845803537420530795300411 : Int) * 5 * ((11 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G001082P03AtanDown ^ 2)) * q11EdgeS005G001082P03AtanH3)) = N3.frac (19400358331234449238893171231102269101860974031851845803537420530795300411) (((55 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (19400358331234449238893171231102269101860974031851845803537420530795300411 : Int) * ((55 * 2 ^ 240 : Nat) : Int) = (19400358331234449238893171231102269101860974031851845803537420530795300411 : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G001082P03AtanDown ^ 2)) * q11EdgeS005G001082P03AtanH3)) = q11EdgeS005G001082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G001082P03AtanDown ^ 2) 2 3 q11EdgeS005G001082P03AtanH3 q11EdgeS005G001082P03AtanH2 q11EdgeS005G001082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_de8210905085ef21 : q11EdgeS005G001082P03AtanH1 = N3.frac (23460350544202586551080590730700048608854410579461337697188084923764244116539157384694745311304451) (((33 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G001082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082P03AtanH1_exact : hsum (-q11EdgeS005G001082P03AtanDown ^ 2) 1 5 = q11EdgeS005G001082P03AtanH1 := by
  have hBridge1 : q11EdgeS005G001082P03AtanDown = N3.frac (55230067935) (1099511627776) := by simp only [q11EdgeS005G001082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (55230067935 : Int) * (55230067935 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3050360404104715164225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G001082P03AtanDown * q11EdgeS005G001082P03AtanDown) = N3.frac (3050360404104715164225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082P03AtanDown ^ 2) = (q11EdgeS005G001082P03AtanDown * q11EdgeS005G001082P03AtanDown) := pow_two q11EdgeS005G001082P03AtanDown
  have hBridge8 : (q11EdgeS005G001082P03AtanDown ^ 2) = N3.frac (3050360404104715164225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G001082P03AtanDown ^ 2)) = N3.frac (-3050360404104715164225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3050360404104715164225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G001082P03AtanH1 = N3.frac (23460350544202586551080590730700048608854410579461337697188084923764244116539157384694745311304451) (((33 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_de8210905085ef21
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G001082P03AtanH2 = N3.frac (19400358331234449238893171231102269101860974031851845803537420530795300411) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_46d5b7cfb664163b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((11 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3050360404104715164225 : Int) * (19400358331234449238893171231102269101860974031851845803537420530795300411 : Int) * (((11 * 2 ^ 320 : Nat) : Int) : Int) = (-11835616975808118421549345721674883925113055487280924076457587426724289015962888519279214999295 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G001082P03AtanDown ^ 2)) * q11EdgeS005G001082P03AtanH2) = N3.frac (-11835616975808118421549345721674883925113055487280924076457587426724289015962888519279214999295) (((11 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((33 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 33 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 32)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 320 : Nat) : Int) + (-11835616975808118421549345721674883925113055487280924076457587426724289015962888519279214999295 : Int) * 3) * (((33 * 2 ^ 320 : Nat) : Int) : Int) = (23460350544202586551080590730700048608854410579461337697188084923764244116539157384694745311304451 : Int) * 3 * ((11 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G001082P03AtanDown ^ 2)) * q11EdgeS005G001082P03AtanH2)) = N3.frac (23460350544202586551080590730700048608854410579461337697188084923764244116539157384694745311304451) (((33 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((33 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 33 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 32)
  have hInt31 : (((33 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 33 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 32)
  have hInt32 : (23460350544202586551080590730700048608854410579461337697188084923764244116539157384694745311304451 : Int) * ((33 * 2 ^ 320 : Nat) : Int) = (23460350544202586551080590730700048608854410579461337697188084923764244116539157384694745311304451 : Int) * ((33 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G001082P03AtanDown ^ 2)) * q11EdgeS005G001082P03AtanH2)) = q11EdgeS005G001082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G001082P03AtanDown ^ 2) 1 4 q11EdgeS005G001082P03AtanH2 q11EdgeS005G001082P03AtanH1 q11EdgeS005G001082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_10bb75c938971e99 : q11EdgeS005G001082P03AtanH0 = N3.frac (28380894484167177127471840425583056272331130372397578896952813272686777494679391065382884407871966418236226225588409605311) (((11 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G001082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082P03AtanH0_exact : hsum (-q11EdgeS005G001082P03AtanDown ^ 2) 0 6 = q11EdgeS005G001082P03AtanH0 := by
  have hBridge1 : q11EdgeS005G001082P03AtanDown = N3.frac (55230067935) (1099511627776) := by simp only [q11EdgeS005G001082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (55230067935 : Int) * (55230067935 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3050360404104715164225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G001082P03AtanDown * q11EdgeS005G001082P03AtanDown) = N3.frac (3050360404104715164225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G001082P03AtanDown ^ 2) = (q11EdgeS005G001082P03AtanDown * q11EdgeS005G001082P03AtanDown) := pow_two q11EdgeS005G001082P03AtanDown
  have hBridge8 : (q11EdgeS005G001082P03AtanDown ^ 2) = N3.frac (3050360404104715164225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G001082P03AtanDown ^ 2)) = N3.frac (-3050360404104715164225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3050360404104715164225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G001082P03AtanH0 = N3.frac (28380894484167177127471840425583056272331130372397578896952813272686777494679391065382884407871966418236226225588409605311) (((11 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_10bb75c938971e99
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G001082P03AtanH1 = N3.frac (23460350544202586551080590730700048608854410579461337697188084923764244116539157384694745311304451) (((33 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_de8210905085ef21
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((33 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 33 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 32)
  have hInt22 : (((11 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3050360404104715164225 : Int) * (23460350544202586551080590730700048608854410579461337697188084923764244116539157384694745311304451 : Int) * (((11 * 2 ^ 400 : Nat) : Int) : Int) = (-23854174788817358743270466450074345295633348723879744184439649260346347505862075543214478209549727558708666111812821825 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((33 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G001082P03AtanDown ^ 2)) * q11EdgeS005G001082P03AtanH1) = N3.frac (-23854174788817358743270466450074345295633348723879744184439649260346347505862075543214478209549727558708666111812821825) (((11 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((11 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 400 : Nat) : Int) + (-23854174788817358743270466450074345295633348723879744184439649260346347505862075543214478209549727558708666111812821825 : Int) * 1) * (((11 * 2 ^ 400 : Nat) : Int) : Int) = (28380894484167177127471840425583056272331130372397578896952813272686777494679391065382884407871966418236226225588409605311 : Int) * 1 * ((11 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G001082P03AtanDown ^ 2)) * q11EdgeS005G001082P03AtanH1)) = N3.frac (28380894484167177127471840425583056272331130372397578896952813272686777494679391065382884407871966418236226225588409605311) (((11 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((11 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt31 : (((11 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt32 : (28380894484167177127471840425583056272331130372397578896952813272686777494679391065382884407871966418236226225588409605311 : Int) * ((11 * 2 ^ 400 : Nat) : Int) = (28380894484167177127471840425583056272331130372397578896952813272686777494679391065382884407871966418236226225588409605311 : Int) * ((11 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G001082P03AtanDown ^ 2)) * q11EdgeS005G001082P03AtanH1)) = q11EdgeS005G001082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G001082P03AtanDown ^ 2) 0 5 q11EdgeS005G001082P03AtanH1 q11EdgeS005G001082P03AtanH0 q11EdgeS005G001082P03AtanH1_exact hBridge33
theorem q11EdgeS005G001082P03AtanP0_exact : (q11EdgeS005G001082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G001082P03AtanP0 := by
  have hBridge1 : q11EdgeS005G001082P03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G001082P03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G001082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_4569dd873d4c42d4 : q11EdgeS005G001082P03AtanP1 = N3.frac (3050360404104715164225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G001082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082P03AtanP1_exact : (q11EdgeS005G001082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G001082P03AtanP1 := by
  have hBridge1 : q11EdgeS005G001082P03AtanP1 = N3.frac (3050360404104715164225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4569dd873d4c42d4
  have hBridge2 : q11EdgeS005G001082P03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G001082P03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G001082P03AtanDown = N3.frac (55230067935) (1099511627776) := by simp only [q11EdgeS005G001082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (55230067935 : Int) * (55230067935 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3050360404104715164225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G001082P03AtanDown * q11EdgeS005G001082P03AtanDown) = N3.frac (3050360404104715164225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082P03AtanDown ^ 2) = (q11EdgeS005G001082P03AtanDown * q11EdgeS005G001082P03AtanDown) := pow_two q11EdgeS005G001082P03AtanDown
  have hBridge10 : (q11EdgeS005G001082P03AtanDown ^ 2) = N3.frac (3050360404104715164225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3050360404104715164225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3050360404104715164225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G001082P03AtanP0 * (q11EdgeS005G001082P03AtanDown ^ 2)) = N3.frac (3050360404104715164225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3050360404104715164225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (3050360404104715164225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G001082P03AtanP0 * (q11EdgeS005G001082P03AtanDown ^ 2)) = q11EdgeS005G001082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082P03AtanDown ^ 2) 0 q11EdgeS005G001082P03AtanP0 q11EdgeS005G001082P03AtanP1 q11EdgeS005G001082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_df95643ae31caca4 : q11EdgeS005G001082P03AtanP2 = N3.frac (9304698594929881197311559959418668719850625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G001082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082P03AtanP2_exact : (q11EdgeS005G001082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G001082P03AtanP2 := by
  have hBridge1 : q11EdgeS005G001082P03AtanP2 = N3.frac (9304698594929881197311559959418668719850625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_df95643ae31caca4
  have hBridge2 : q11EdgeS005G001082P03AtanP1 = N3.frac (3050360404104715164225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4569dd873d4c42d4
  have hBridge3 : q11EdgeS005G001082P03AtanDown = N3.frac (55230067935) (1099511627776) := by simp only [q11EdgeS005G001082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (55230067935 : Int) * (55230067935 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3050360404104715164225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G001082P03AtanDown * q11EdgeS005G001082P03AtanDown) = N3.frac (3050360404104715164225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082P03AtanDown ^ 2) = (q11EdgeS005G001082P03AtanDown * q11EdgeS005G001082P03AtanDown) := pow_two q11EdgeS005G001082P03AtanDown
  have hBridge10 : (q11EdgeS005G001082P03AtanDown ^ 2) = N3.frac (3050360404104715164225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3050360404104715164225 : Int) * (3050360404104715164225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (9304698594929881197311559959418668719850625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G001082P03AtanP1 * (q11EdgeS005G001082P03AtanDown ^ 2)) = N3.frac (9304698594929881197311559959418668719850625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9304698594929881197311559959418668719850625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (9304698594929881197311559959418668719850625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G001082P03AtanP1 * (q11EdgeS005G001082P03AtanDown ^ 2)) = q11EdgeS005G001082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082P03AtanDown ^ 2) 1 q11EdgeS005G001082P03AtanP1 q11EdgeS005G001082P03AtanP2 q11EdgeS005G001082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e2c2dfe7468fb2ca : q11EdgeS005G001082P03AtanP3 = N3.frac (28382684166102887802135503013618773551067175525182528714343890625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G001082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082P03AtanP3_exact : (q11EdgeS005G001082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G001082P03AtanP3 := by
  have hBridge1 : q11EdgeS005G001082P03AtanP3 = N3.frac (28382684166102887802135503013618773551067175525182528714343890625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e2c2dfe7468fb2ca
  have hBridge2 : q11EdgeS005G001082P03AtanP2 = N3.frac (9304698594929881197311559959418668719850625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_df95643ae31caca4
  have hBridge3 : q11EdgeS005G001082P03AtanDown = N3.frac (55230067935) (1099511627776) := by simp only [q11EdgeS005G001082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (55230067935 : Int) * (55230067935 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3050360404104715164225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G001082P03AtanDown * q11EdgeS005G001082P03AtanDown) = N3.frac (3050360404104715164225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082P03AtanDown ^ 2) = (q11EdgeS005G001082P03AtanDown * q11EdgeS005G001082P03AtanDown) := pow_two q11EdgeS005G001082P03AtanDown
  have hBridge10 : (q11EdgeS005G001082P03AtanDown ^ 2) = N3.frac (3050360404104715164225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9304698594929881197311559959418668719850625 : Int) * (3050360404104715164225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (28382684166102887802135503013618773551067175525182528714343890625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G001082P03AtanP2 * (q11EdgeS005G001082P03AtanDown ^ 2)) = N3.frac (28382684166102887802135503013618773551067175525182528714343890625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (28382684166102887802135503013618773551067175525182528714343890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (28382684166102887802135503013618773551067175525182528714343890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G001082P03AtanP2 * (q11EdgeS005G001082P03AtanDown ^ 2)) = q11EdgeS005G001082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082P03AtanDown ^ 2) 2 q11EdgeS005G001082P03AtanP2 q11EdgeS005G001082P03AtanP3 q11EdgeS005G001082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_bf34c568274b345a : q11EdgeS005G001082P03AtanP4 = N3.frac (86577415942490105375288496109812748094991856450077776171954019919230111119922312890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G001082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082P03AtanP4_exact : (q11EdgeS005G001082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G001082P03AtanP4 := by
  have hBridge1 : q11EdgeS005G001082P03AtanP4 = N3.frac (86577415942490105375288496109812748094991856450077776171954019919230111119922312890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bf34c568274b345a
  have hBridge2 : q11EdgeS005G001082P03AtanP3 = N3.frac (28382684166102887802135503013618773551067175525182528714343890625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e2c2dfe7468fb2ca
  have hBridge3 : q11EdgeS005G001082P03AtanDown = N3.frac (55230067935) (1099511627776) := by simp only [q11EdgeS005G001082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (55230067935 : Int) * (55230067935 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3050360404104715164225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G001082P03AtanDown * q11EdgeS005G001082P03AtanDown) = N3.frac (3050360404104715164225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082P03AtanDown ^ 2) = (q11EdgeS005G001082P03AtanDown * q11EdgeS005G001082P03AtanDown) := pow_two q11EdgeS005G001082P03AtanDown
  have hBridge10 : (q11EdgeS005G001082P03AtanDown ^ 2) = N3.frac (3050360404104715164225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (28382684166102887802135503013618773551067175525182528714343890625 : Int) * (3050360404104715164225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (86577415942490105375288496109812748094991856450077776171954019919230111119922312890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G001082P03AtanP3 * (q11EdgeS005G001082P03AtanDown ^ 2)) = N3.frac (86577415942490105375288496109812748094991856450077776171954019919230111119922312890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (86577415942490105375288496109812748094991856450077776171954019919230111119922312890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (86577415942490105375288496109812748094991856450077776171954019919230111119922312890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G001082P03AtanP3 * (q11EdgeS005G001082P03AtanDown ^ 2)) = q11EdgeS005G001082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082P03AtanDown ^ 2) 3 q11EdgeS005G001082P03AtanP3 q11EdgeS005G001082P03AtanP4 q11EdgeS005G001082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_4e383eccbfe57aff : q11EdgeS005G001082P03AtanP5 = N3.frac (264092321480676126927161573149891732770281905168534879303510757516115766159722221119148946476083631337890625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G001082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082P03AtanP5_exact : (q11EdgeS005G001082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G001082P03AtanP5 := by
  have hBridge1 : q11EdgeS005G001082P03AtanP5 = N3.frac (264092321480676126927161573149891732770281905168534879303510757516115766159722221119148946476083631337890625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4e383eccbfe57aff
  have hBridge2 : q11EdgeS005G001082P03AtanP4 = N3.frac (86577415942490105375288496109812748094991856450077776171954019919230111119922312890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bf34c568274b345a
  have hBridge3 : q11EdgeS005G001082P03AtanDown = N3.frac (55230067935) (1099511627776) := by simp only [q11EdgeS005G001082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (55230067935 : Int) * (55230067935 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3050360404104715164225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G001082P03AtanDown * q11EdgeS005G001082P03AtanDown) = N3.frac (3050360404104715164225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082P03AtanDown ^ 2) = (q11EdgeS005G001082P03AtanDown * q11EdgeS005G001082P03AtanDown) := pow_two q11EdgeS005G001082P03AtanDown
  have hBridge10 : (q11EdgeS005G001082P03AtanDown ^ 2) = N3.frac (3050360404104715164225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (86577415942490105375288496109812748094991856450077776171954019919230111119922312890625 : Int) * (3050360404104715164225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (264092321480676126927161573149891732770281905168534879303510757516115766159722221119148946476083631337890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G001082P03AtanP4 * (q11EdgeS005G001082P03AtanDown ^ 2)) = N3.frac (264092321480676126927161573149891732770281905168534879303510757516115766159722221119148946476083631337890625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (264092321480676126927161573149891732770281905168534879303510757516115766159722221119148946476083631337890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (264092321480676126927161573149891732770281905168534879303510757516115766159722221119148946476083631337890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G001082P03AtanP4 * (q11EdgeS005G001082P03AtanDown ^ 2)) = q11EdgeS005G001082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082P03AtanDown ^ 2) 4 q11EdgeS005G001082P03AtanP4 q11EdgeS005G001082P03AtanP5 q11EdgeS005G001082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_41b9ff6d9e42b3f9 : q11EdgeS005G001082P03AtanP6 = N3.frac (805576760472747579541102350641993967274917414781791626419617319104112607566094018478311522473834287248113939873194073261962890625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G001082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082P03AtanP6_exact : (q11EdgeS005G001082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G001082P03AtanP6 := by
  have hBridge1 : q11EdgeS005G001082P03AtanP6 = N3.frac (805576760472747579541102350641993967274917414781791626419617319104112607566094018478311522473834287248113939873194073261962890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_41b9ff6d9e42b3f9
  have hBridge2 : q11EdgeS005G001082P03AtanP5 = N3.frac (264092321480676126927161573149891732770281905168534879303510757516115766159722221119148946476083631337890625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4e383eccbfe57aff
  have hBridge3 : q11EdgeS005G001082P03AtanDown = N3.frac (55230067935) (1099511627776) := by simp only [q11EdgeS005G001082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (55230067935 : Int) * (55230067935 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3050360404104715164225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G001082P03AtanDown * q11EdgeS005G001082P03AtanDown) = N3.frac (3050360404104715164225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G001082P03AtanDown ^ 2) = (q11EdgeS005G001082P03AtanDown * q11EdgeS005G001082P03AtanDown) := pow_two q11EdgeS005G001082P03AtanDown
  have hBridge10 : (q11EdgeS005G001082P03AtanDown ^ 2) = N3.frac (3050360404104715164225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (264092321480676126927161573149891732770281905168534879303510757516115766159722221119148946476083631337890625 : Int) * (3050360404104715164225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (805576760472747579541102350641993967274917414781791626419617319104112607566094018478311522473834287248113939873194073261962890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G001082P03AtanP5 * (q11EdgeS005G001082P03AtanDown ^ 2)) = N3.frac (805576760472747579541102350641993967274917414781791626419617319104112607566094018478311522473834287248113939873194073261962890625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (805576760472747579541102350641993967274917414781791626419617319104112607566094018478311522473834287248113939873194073261962890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (805576760472747579541102350641993967274917414781791626419617319104112607566094018478311522473834287248113939873194073261962890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G001082P03AtanP5 * (q11EdgeS005G001082P03AtanDown ^ 2)) = q11EdgeS005G001082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G001082P03AtanDown ^ 2) 5 q11EdgeS005G001082P03AtanP5 q11EdgeS005G001082P03AtanP6 q11EdgeS005G001082P03AtanP5_exact hBridge19
def q11EdgeS005G001082P03AtanSeries : QI := ⟨((24634551615666338253189747912843139000010721227559421077574304814084437938053241342138954068511869509310071032583027734331890724176996314552982177472504798955 : Rat) / (143 * 2 ^ 520)), ((24634551616112749274710237372806281155432920925682859493960219766741641403010987218889858935027161431442546011568115767686268067225352312421825416961245700373 : Rat) / (143 * 2 ^ 520))⟩
def q11EdgeS005G001082P03AtanShifted : QI := ⟨((162356449313192909300880156190385198406145147384412403761774631655725641554295528608436159380566623686953471747023545975606585925865211537224345939856125817625743184979546343 : Rat) / (68187713623046875 * 2 ^ 520)), ((162356449313405774664006587890453901461547619692217349722496925307600875109960282529030694828702106632328550898793366205153730829674209110704235552831589990680723960346717977 : Rat) / (68187713623046875 * 2 ^ 520))⟩
def q11EdgeS005G001082P03AtanPositive : QI := ⟨((162356449313192909300880156190385198406145147384412403761774631655725641554295528608436159380566623686953471747023545975606585925865211537224345939856125817625743184979546343 : Rat) / (68187713623046875 * 2 ^ 520)), ((162356449313405774664006587890453901461547619692217349722496925307600875109960282529030694828702106632328550898793366205153730829674209110704235552831589990680723960346717977 : Rat) / (68187713623046875 * 2 ^ 520))⟩
def q11EdgeS005G001082P03AtanValue : QI := ⟨((762720637587 : Rat) / 1099511627776), ((762720637589 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_2b886ecfe0ce0588 : q11EdgeS005G001082P03AtanSeries.lo = N3.frac (24634551615666338253189747912843139000010721227559421077574304814084437938053241342138954068511869509310071032583027734331890724176996314552982177472504798955) (((143 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G001082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fff4e9b46d7df625 : q11EdgeS005G001082P03AtanSeries.hi = N3.frac (24634551616112749274710237372806281155432920925682859493960219766741641403010987218889858935027161431442546011568115767686268067225352312421825416961245700373) (((143 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G001082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082P03AtanSeries_exact : atser q11EdgeS005G001082P03AtanRatio = q11EdgeS005G001082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G001082P03AtanRatio q11EdgeS005G001082P03AtanDown q11EdgeS005G001082P03AtanUp q11EdgeS005G001082P03AtanH0 q11EdgeS005G001082P03AtanP6 q11EdgeS005G001082P03AtanSeries
    q11EdgeS005G001082P03AtanDown_exact q11EdgeS005G001082P03AtanUp_exact q11EdgeS005G001082P03AtanH0_exact q11EdgeS005G001082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G001082P03AtanDown = N3.frac (55230067935) (1099511627776) := by simp only [q11EdgeS005G001082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G001082P03AtanUp = N3.frac (1725939623) (34359738368) := by simp only [q11EdgeS005G001082P03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G001082P03AtanH0 = N3.frac (28380894484167177127471840425583056272331130372397578896952813272686777494679391065382884407871966418236226225588409605311) (((11 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_10bb75c938971e99
  have hBridge7 : q11EdgeS005G001082P03AtanP6 = N3.frac (805576760472747579541102350641993967274917414781791626419617319104112607566094018478311522473834287248113939873194073261962890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_41b9ff6d9e42b3f9
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (55230067935 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G001082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((11 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt14 : (((11 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt15 : (55230067935 : Int) * (28380894484167177127471840425583056272331130372397578896952813272686777494679391065382884407871966418236226225588409605311 : Int) * (((11 * 2 ^ 440 : Nat) : Int) : Int) = (1567478730416619974647447901504431509905776191282860131308226241539860401007371869585528732633020954061225397317276497849933066802785 : Int) * 1099511627776 * ((11 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G001082P03AtanDown * q11EdgeS005G001082P03AtanH0) = N3.frac (1567478730416619974647447901504431509905776191282860131308226241539860401007371869585528732633020954061225397317276497849933066802785) (((11 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (55230067935 : Int) * (805576760472747579541102350641993967274917414781791626419617319104112607566094018478311522473834287248113939873194073261962890625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (44492059207767071534161898950745517676453855639912924728169605350822712653765367643154290710323146944645637099817013951697577500667724609375 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G001082P03AtanDown * q11EdgeS005G001082P03AtanP6) = N3.frac (44492059207767071534161898950745517676453855639912924728169605350822712653765367643154290710323146944645637099817013951697577500667724609375) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (44492059207767071534161898950745517676453855639912924728169605350822712653765367643154290710323146944645637099817013951697577500667724609375 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (44492059207767071534161898950745517676453855639912924728169605350822712653765367643154290710323146944645637099817013951697577500667724609375 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G001082P03AtanDown * q11EdgeS005G001082P03AtanP6) / (13 : Rat)) = N3.frac (44492059207767071534161898950745517676453855639912924728169605350822712653765367643154290710323146944645637099817013951697577500667724609375) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((11 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt32 : ((1567478730416619974647447901504431509905776191282860131308226241539860401007371869585528732633020954061225397317276497849933066802785 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (44492059207767071534161898950745517676453855639912924728169605350822712653765367643154290710323146944645637099817013951697577500667724609375 : Int) * ((11 * 2 ^ 440 : Nat) : Int)) * (((143 * 2 ^ 520 : Nat) : Int) : Int) = (24634551615666338253189747912843139000010721227559421077574304814084437938053241342138954068511869509310071032583027734331890724176996314552982177472504798955 : Int) * ((11 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G001082P03AtanDown * q11EdgeS005G001082P03AtanH0) - ((q11EdgeS005G001082P03AtanDown * q11EdgeS005G001082P03AtanP6) / (13 : Rat))) = N3.frac (24634551615666338253189747912843139000010721227559421077574304814084437938053241342138954068511869509310071032583027734331890724176996314552982177472504798955) (((143 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((11 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt37 : ((1567478730416619974647447901504431509905776191282860131308226241539860401007371869585528732633020954061225397317276497849933066802785 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (44492059207767071534161898950745517676453855639912924728169605350822712653765367643154290710323146944645637099817013951697577500667724609375 : Int) * ((11 * 2 ^ 440 : Nat) : Int)) * (((143 * 2 ^ 520 : Nat) : Int) : Int) = (24634551615666339232015050483718712751572498143960809959559128892168781957784559060238632451349957658704466659692260516535906920151303251899687192162446205205 : Int) * ((11 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G001082P03AtanDown * q11EdgeS005G001082P03AtanH0) + ((q11EdgeS005G001082P03AtanDown * q11EdgeS005G001082P03AtanP6) / (13 : Rat))) = N3.frac (24634551615666339232015050483718712751572498143960809959559128892168781957784559060238632451349957658704466659692260516535906920151303251899687192162446205205) (((143 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1725939623 : Int) * 1099511627776 - (55230067935 : Int) * 34359738368) * (1099511627776 : Int) = (1 : Int) * 34359738368 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G001082P03AtanUp - q11EdgeS005G001082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt47 : ((24634551615666339232015050483718712751572498143960809959559128892168781957784559060238632451349957658704466659692260516535906920151303251899687192162446205205 : Int) * 1099511627776 + (1 : Int) * ((143 * 2 ^ 520 : Nat) : Int)) * (((143 * 2 ^ 520 : Nat) : Int) : Int) = (24634551616112749274710237372806281155432920925682859493960219766741641403010987218889858935027161431442546011568115767686268067225352312421825416961245700373 : Int) * ((143 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G001082P03AtanDown * q11EdgeS005G001082P03AtanH0) + ((q11EdgeS005G001082P03AtanDown * q11EdgeS005G001082P03AtanP6) / (13 : Rat))) + (q11EdgeS005G001082P03AtanUp - q11EdgeS005G001082P03AtanDown)) = N3.frac (24634551616112749274710237372806281155432920925682859493960219766741641403010987218889858935027161431442546011568115767686268067225352312421825416961245700373) (((143 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G001082P03AtanSeries.lo = N3.frac (24634551615666338253189747912843139000010721227559421077574304814084437938053241342138954068511869509310071032583027734331890724176996314552982177472504798955) (((143 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2b886ecfe0ce0588
  have hBridge52 : q11EdgeS005G001082P03AtanSeries.hi = N3.frac (24634551616112749274710237372806281155432920925682859493960219766741641403010987218889858935027161431442546011568115767686268067225352312421825416961245700373) (((143 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fff4e9b46d7df625
  have hInt53 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt54 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt55 : (24634551615666338253189747912843139000010721227559421077574304814084437938053241342138954068511869509310071032583027734331890724176996314552982177472504798955 : Int) * ((143 * 2 ^ 520 : Nat) : Int) = (24634551615666338253189747912843139000010721227559421077574304814084437938053241342138954068511869509310071032583027734331890724176996314552982177472504798955 : Int) * ((143 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G001082P03AtanDown * q11EdgeS005G001082P03AtanH0) - ((q11EdgeS005G001082P03AtanDown * q11EdgeS005G001082P03AtanP6) / (13 : Rat))) = q11EdgeS005G001082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt58 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt59 : (24634551616112749274710237372806281155432920925682859493960219766741641403010987218889858935027161431442546011568115767686268067225352312421825416961245700373 : Int) * ((143 * 2 ^ 520 : Nat) : Int) = (24634551616112749274710237372806281155432920925682859493960219766741641403010987218889858935027161431442546011568115767686268067225352312421825416961245700373 : Int) * ((143 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G001082P03AtanDown * q11EdgeS005G001082P03AtanH0) + ((q11EdgeS005G001082P03AtanDown * q11EdgeS005G001082P03AtanP6) / (13 : Rat))) + (q11EdgeS005G001082P03AtanUp - q11EdgeS005G001082P03AtanDown)) = q11EdgeS005G001082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_71bcfe77a6f6fc29 : q11EdgeS005G001082P03AtanShifted.lo = N3.frac (162356449313192909300880156190385198406145147384412403761774631655725641554295528608436159380566623686953471747023545975606585925865211537224345939856125817625743184979546343) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G001082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e5ad5e140e5cd8cc : q11EdgeS005G001082P03AtanShifted.hi = N3.frac (162356449313405774664006587890453901461547619692217349722496925307600875109960282529030694828702106632328550898793366205153730829674209110704235552831589990680723960346717977) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G001082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082P03AtanShifted_exact : atanS q11EdgeS005G001082P03AtanReduced = q11EdgeS005G001082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G001082P03AtanReduced q11EdgeS005G001082P03AtanRatio q11EdgeS005G001082P03AtanIndex q11EdgeS005G001082P03AtanSeries q11EdgeS005G001082P03AtanShifted
    q11EdgeS005G001082P03AtanIndex_exact q11EdgeS005G001082P03AtanRatio_exact q11EdgeS005G001082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G001082P03AtanSeries.lo = N3.frac (24634551615666338253189747912843139000010721227559421077574304814084437938053241342138954068511869509310071032583027734331890724176996314552982177472504798955) (((143 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2b886ecfe0ce0588
  have hBridge9 : q11EdgeS005G001082P03AtanSeries.hi = N3.frac (24634551616112749274710237372806281155432920925682859493960219766741641403010987218889858935027161431442546011568115767686268067225352312421825416961245700373) (((143 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fff4e9b46d7df625
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt12 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt13 : ((643501108793284386802 : Int) * ((143 * 2 ^ 520 : Nat) : Int) + (24634551615666338253189747912843139000010721227559421077574304814084437938053241342138954068511869509310071032583027734331890724176996314552982177472504798955 : Int) * 1000000000000000000000) * (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) = (162356449313192909300880156190385198406145147384412403761774631655725641554295528608436159380566623686953471747023545975606585925865211537224345939856125817625743184979546343 : Int) * 1000000000000000000000 * ((143 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G001082P03AtanSeries.lo) = N3.frac (162356449313192909300880156190385198406145147384412403761774631655725641554295528608436159380566623686953471747023545975606585925865211537224345939856125817625743184979546343) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt17 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt18 : ((643501108793284386803 : Int) * ((143 * 2 ^ 520 : Nat) : Int) + (24634551616112749274710237372806281155432920925682859493960219766741641403010987218889858935027161431442546011568115767686268067225352312421825416961245700373 : Int) * 1000000000000000000000) * (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) = (162356449313405774664006587890453901461547619692217349722496925307600875109960282529030694828702106632328550898793366205153730829674209110704235552831589990680723960346717977 : Int) * 1000000000000000000000 * ((143 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G001082P03AtanSeries.hi) = N3.frac (162356449313405774664006587890453901461547619692217349722496925307600875109960282529030694828702106632328550898793366205153730829674209110704235552831589990680723960346717977) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G001082P03AtanShifted.lo = N3.frac (162356449313192909300880156190385198406145147384412403761774631655725641554295528608436159380566623686953471747023545975606585925865211537224345939856125817625743184979546343) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_71bcfe77a6f6fc29
  have hBridge21 : q11EdgeS005G001082P03AtanShifted.hi = N3.frac (162356449313405774664006587890453901461547619692217349722496925307600875109960282529030694828702106632328550898793366205153730829674209110704235552831589990680723960346717977) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e5ad5e140e5cd8cc
  have hInt22 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt23 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt24 : (162356449313192909300880156190385198406145147384412403761774631655725641554295528608436159380566623686953471747023545975606585925865211537224345939856125817625743184979546343 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) = (162356449313192909300880156190385198406145147384412403761774631655725641554295528608436159380566623686953471747023545975606585925865211537224345939856125817625743184979546343 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G001082P03AtanSeries.lo) = q11EdgeS005G001082P03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt27 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt28 : (162356449313405774664006587890453901461547619692217349722496925307600875109960282529030694828702106632328550898793366205153730829674209110704235552831589990680723960346717977 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) = (162356449313405774664006587890453901461547619692217349722496925307600875109960282529030694828702106632328550898793366205153730829674209110704235552831589990680723960346717977 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G001082P03AtanSeries.hi) = q11EdgeS005G001082P03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G001082P03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_abe9717b2305cb0f : q11EdgeS005G001082P03AtanPositive.lo = N3.frac (162356449313192909300880156190385198406145147384412403761774631655725641554295528608436159380566623686953471747023545975606585925865211537224345939856125817625743184979546343) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G001082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ff792b982d4720c6 : q11EdgeS005G001082P03AtanPositive.hi = N3.frac (162356449313405774664006587890453901461547619692217349722496925307600875109960282529030694828702106632328550898793366205153730829674209110704235552831589990680723960346717977) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G001082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G001082P03AtanPositive_exact : atanP q11EdgeS005G001082P03AtanMagnitude = q11EdgeS005G001082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G001082P03AtanMagnitude q11EdgeS005G001082P03AtanReduced q11EdgeS005G001082P03AtanShifted q11EdgeS005G001082P03AtanPositive
    q11EdgeS005G001082P03AtanReduced_exact q11EdgeS005G001082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G001082P03AtanMagnitude = N3.frac (1720506841426900089279) (2069012861712500000000) := by simp only [q11EdgeS005G001082P03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (2069012861712500000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (1720506841426900089279 : Int) * 1 ≤ (1 : Int) * 2069012861712500000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G001082P03AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G001082P03AtanShifted.lo = N3.frac (162356449313192909300880156190385198406145147384412403761774631655725641554295528608436159380566623686953471747023545975606585925865211537224345939856125817625743184979546343) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_71bcfe77a6f6fc29
  have hBridge10 : q11EdgeS005G001082P03AtanShifted.hi = N3.frac (162356449313405774664006587890453901461547619692217349722496925307600875109960282529030694828702106632328550898793366205153730829674209110704235552831589990680723960346717977) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e5ad5e140e5cd8cc
  have hBridge11 : q11EdgeS005G001082P03AtanPositive.lo = N3.frac (162356449313192909300880156190385198406145147384412403761774631655725641554295528608436159380566623686953471747023545975606585925865211537224345939856125817625743184979546343) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_abe9717b2305cb0f
  have hBridge12 : q11EdgeS005G001082P03AtanPositive.hi = N3.frac (162356449313405774664006587890453901461547619692217349722496925307600875109960282529030694828702106632328550898793366205153730829674209110704235552831589990680723960346717977) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ff792b982d4720c6
  have hInt13 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt14 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt15 : (162356449313192909300880156190385198406145147384412403761774631655725641554295528608436159380566623686953471747023545975606585925865211537224345939856125817625743184979546343 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) = (162356449313192909300880156190385198406145147384412403761774631655725641554295528608436159380566623686953471747023545975606585925865211537224345939856125817625743184979546343 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G001082P03AtanShifted.lo = q11EdgeS005G001082P03AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt18 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt19 : (162356449313405774664006587890453901461547619692217349722496925307600875109960282529030694828702106632328550898793366205153730829674209110704235552831589990680723960346717977 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) = (162356449313405774664006587890453901461547619692217349722496925307600875109960282529030694828702106632328550898793366205153730829674209110704235552831589990680723960346717977 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G001082P03AtanShifted.hi = q11EdgeS005G001082P03AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G001082P03AtanValue_exact : atanI q11EdgeS005G001082P03AtanArgument = q11EdgeS005G001082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G001082P03AtanArgument q11EdgeS005G001082P03AtanMagnitude q11EdgeS005G001082P03AtanPositive q11EdgeS005G001082P03AtanValue
    q11EdgeS005G001082P03AtanMagnitude_exact q11EdgeS005G001082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G001082P03AtanArgument = N3.frac (1720506841426900089279) (2069012861712500000000) := by simp only [q11EdgeS005G001082P03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (2069012861712500000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 2069012861712500000000 ≤ (1720506841426900089279 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G001082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G001082P03AtanPositive.lo = N3.frac (162356449313192909300880156190385198406145147384412403761774631655725641554295528608436159380566623686953471747023545975606585925865211537224345939856125817625743184979546343) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_abe9717b2305cb0f
  have hBridge10 : q11EdgeS005G001082P03AtanPositive.hi = N3.frac (162356449313405774664006587890453901461547619692217349722496925307600875109960282529030694828702106632328550898793366205153730829674209110704235552831589990680723960346717977) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ff792b982d4720c6
  have hInt11 : 0 < ((68187713623046875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt12 : (762720637587 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) ≤ (162356449313192909300880156190385198406145147384412403761774631655725641554295528608436159380566623686953471747023545975606585925865211537224345939856125817625743184979546343 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 182609607480414383416868013302012933685231920755187372382985591329979274322089700053129091764613573712781869425058876980703872222980100456693519388226392878599672857958023168 rfl
  have hInt13 : (162356449313192909300880156190385198406145147384412403761774631655725641554295528608436159380566623686953471747023545975606585925865211537224345939856125817625743184979546343 : Int) * 1099511627776 < ((762720637587 : Int)+1) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 51437820984159760289075050021160405698257985536891760065069741488894292120844530621024719836688573523506528490061668096455161620050705146619470334413991121400327142041976831 rfl
  have hBridge14 : (rdn q11EdgeS005G001082P03AtanPositive.lo) = N3.frac (762720637587) 1099511627776 := root129_rdn_cert (762720637587 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((68187713623046875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt16 : ((762720637589 : Int)-1) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) < (162356449313405774664006587890453901461547619692217349722496925307600875109960282529030694828702106632328550898793366205153730829674209110704235552831589990680723960346717977 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 182610120924112486743951657457596632271121457240593493800539780160235596862530989648953757616551595503769863370213596423918702991656892016827793330437679946945160230471729151 rfl
  have hInt17 : (162356449313405774664006587890453901461547619692217349722496925307600875109960282529030694828702106632328550898793366205153730829674209110704235552831589990680723960346717977 : Int) * 1099511627776 ≤ (762720637589 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 51437307540461656961991405865576707112368449051485638647515552658637969580403241025200053984750551732518534544906948653240330851373913586485196392202704053054839769528270848 rfl
  have hBridge18 : (rup q11EdgeS005G001082P03AtanPositive.hi) = N3.frac (762720637589) 1099511627776 := root129_rup_cert (762720637589 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G001082P03AtanValue.lo = N3.frac (762720637587) (1099511627776) := by simp only [q11EdgeS005G001082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G001082P03AtanValue.hi = N3.frac (762720637589) (1099511627776) := by simp only [q11EdgeS005G001082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (762720637587 : Int) * 1099511627776 = (762720637587 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G001082P03AtanPositive.lo) = q11EdgeS005G001082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (762720637589 : Int) * 1099511627776 = (762720637589 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G001082P03AtanPositive.hi) = q11EdgeS005G001082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G001082P03 : EV := ⟨⟨((11221787533 : Rat) / 68719476736), ((44887150133 : Rat) / 274877906944)⟩, ⟨((761785003051 : Rat) / 2199023255552), ((761785003053 : Rat) / 2199023255552)⟩, ⟨((762720637587 : Rat) / 1099511627776), ((762720637589 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G001082P03AtU_exact : edge q11EdgeS005G001082P03U q11EdgeS005G001082Y = q11EdgeS005G001082P03 := by
  refine q11Edge082_exact q11EdgeS005G001082P03U q11EdgeS005G001082Y q11EdgeS005G001082P03LogArgument q11EdgeS005G001082P03AtanArgument q11EdgeS005G001082P03LogValue q11EdgeS005G001082P03AtanValue q11EdgeS005G001082P03
    q11EdgeS005G001082P03LogArgument_exact q11EdgeS005G001082P03AtanArgument_exact q11EdgeS005G001082P03LogValue_exact q11EdgeS005G001082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G001082P03U = N3.frac (1720506841426900089279) (1903048450171697511250) := by simp only [q11EdgeS005G001082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G001082Y = N3.frac (1655210289370000000) (1522438760137358009) := by simp only [q11EdgeS005G001082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt17 : 0 < (1903048450171697511250 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 1903048450171697511250 ≤ (1720506841426900089279 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G001082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (1522438760137358009 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 1522438760137358009 ≤ (1655210289370000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G001082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G001082P03LogValue.lo = N3.frac (761785003051) (1099511627776) := by simp only [q11EdgeS005G001082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G001082P03LogValue.hi = N3.frac (761785003053) (1099511627776) := by simp only [q11EdgeS005G001082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (761785003051 : Int) * (2199023255552 : Int) = (761785003051 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082P03LogValue.lo) = N3.frac (761785003051) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (761785003053 : Int) * (2199023255552 : Int) = (761785003053 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082P03LogValue.hi) = N3.frac (761785003053) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G001082P03AtanValue.lo = N3.frac (762720637587) (1099511627776) := by simp only [q11EdgeS005G001082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G001082P03AtanValue.hi = N3.frac (762720637589) (1099511627776) := by simp only [q11EdgeS005G001082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((761785003051 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1437238252501 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082P03LogValue.lo) - (1 : Rat)) = N3.frac (-1437238252501) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1903048450171697511250 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (4184847798369754314559151144960000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (1720506841426900089279 : Int) * (-1437238252501 : Int) * (4184847798369754314559151144960000 : Int) = (-2472778246188412997648870845036779 : Int) * 1903048450171697511250 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G001082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082P03LogValue.lo) - (1 : Rat))) = N3.frac (-2472778246188412997648870845036779) (4184847798369754314559151144960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1522438760137358009 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (13077649369905482232997347328 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (1655210289370000000 : Int) * (762720637587 : Int) * (13077649369905482232997347328 : Int) = (9862992556631634129298359375 : Int) * 1522438760137358009 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G001082Y * q11EdgeS005G001082P03AtanValue.lo) = N3.frac (9862992556631634129298359375) (13077649369905482232997347328) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (4184847798369754314559151144960000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (13077649369905482232997347328 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (4184847798369754314559151144960000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-2472778246188412997648870845036779 : Int) * 13077649369905482232997347328 + (9862992556631634129298359375 : Int) * 4184847798369754314559151144960000) * (4184847798369754314559151144960000 : Int) = (683379371933709923726604154963221 : Int) * 4184847798369754314559151144960000 * 13077649369905482232997347328 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G001082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G001082Y * q11EdgeS005G001082P03AtanValue.lo)) = N3.frac (683379371933709923726604154963221) (4184847798369754314559151144960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((761785003053 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1437238252499 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082P03LogValue.hi) - (1 : Rat)) = N3.frac (-1437238252499) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1903048450171697511250 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (4184847798369754314559151144960000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (1720506841426900089279 : Int) * (-1437238252499 : Int) * (4184847798369754314559151144960000 : Int) = (-2472778246184971983966017044858221 : Int) * 1903048450171697511250 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G001082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082P03LogValue.hi) - (1 : Rat))) = N3.frac (-2472778246184971983966017044858221) (4184847798369754314559151144960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1522438760137358009 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (13077649369905482232997347328 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (1655210289370000000 : Int) * (762720637589 : Int) * (13077649369905482232997347328 : Int) = (9862992556657496790069765625 : Int) * 1522438760137358009 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G001082Y * q11EdgeS005G001082P03AtanValue.hi) = N3.frac (9862992556657496790069765625) (13077649369905482232997347328) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (4184847798369754314559151144960000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (13077649369905482232997347328 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (4184847798369754314559151144960000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-2472778246184971983966017044858221 : Int) * 13077649369905482232997347328 + (9862992556657496790069765625 : Int) * 4184847798369754314559151144960000) * (4184847798369754314559151144960000 : Int) = (683379371945426988856307955141779 : Int) * 4184847798369754314559151144960000 * 13077649369905482232997347328 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G001082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G001082Y * q11EdgeS005G001082P03AtanValue.hi)) = N3.frac (683379371945426988856307955141779) (4184847798369754314559151144960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (4184847798369754314559151144960000 : Nat) := by decide +kernel
  have hInt79 : (179548600528 : Int) * 4184847798369754314559151144960000 ≤ (683379371933709923726604154963221 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (683379371933709923726604154963221 : Int) * 1099511627776 < ((179548600528 : Int)+1) * 4184847798369754314559151144960000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G001082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G001082Y * q11EdgeS005G001082P03AtanValue.lo))) = N3.frac (179548600528) 1099511627776 := root129_rdn_cert (179548600528 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (4184847798369754314559151144960000 : Nat) := by decide +kernel
  have hInt83 : ((179548600532 : Int)-1) * 4184847798369754314559151144960000 < (683379371945426988856307955141779 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (683379371945426988856307955141779 : Int) * 1099511627776 ≤ (179548600532 : Int) * 4184847798369754314559151144960000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G001082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G001082Y * q11EdgeS005G001082P03AtanValue.hi))) = N3.frac (179548600532) 1099511627776 := root129_rup_cert (179548600532 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G001082P03.g.lo = N3.frac (11221787533) (68719476736) := by simp only [q11EdgeS005G001082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (179548600528 : Int) * 68719476736 = (11221787533 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G001082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G001082Y * q11EdgeS005G001082P03AtanValue.lo))) = q11EdgeS005G001082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G001082P03.g.hi = N3.frac (44887150133) (274877906944) := by simp only [q11EdgeS005G001082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (179548600532 : Int) * 274877906944 = (44887150133 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G001082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G001082Y * q11EdgeS005G001082P03AtanValue.hi))) = q11EdgeS005G001082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G001082P03.l.lo = N3.frac (761785003051) (2199023255552) := by simp only [q11EdgeS005G001082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (761785003051 : Int) * 2199023255552 = (761785003051 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082P03LogValue.lo) = q11EdgeS005G001082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G001082P03.l.hi = N3.frac (761785003053) (2199023255552) := by simp only [q11EdgeS005G001082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (761785003053 : Int) * 2199023255552 = (761785003053 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G001082P03LogValue.hi) = q11EdgeS005G001082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G001082P03.a.lo = N3.frac (762720637587) (1099511627776) := by simp only [q11EdgeS005G001082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (762720637587 : Int) * 1099511627776 = (762720637587 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G001082P03AtanValue.lo = q11EdgeS005G001082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G001082P03.a.hi = N3.frac (762720637589) (1099511627776) := by simp only [q11EdgeS005G001082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (762720637589 : Int) * 1099511627776 = (762720637589 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G001082P03AtanValue.hi = q11EdgeS005G001082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G001082P03_exact : edge (q11EdgeS005G001082X - pinnedEdge 3) q11EdgeS005G001082Y = q11EdgeS005G001082P03 := by
  rw [q11EdgeS005G001082P03U_exact]
  exact q11EdgeS005G001082P03AtU_exact

end Li2Lean.P0.Q11Data
end
