/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G009.Coordinates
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

def q11EdgeS005G009082P01U : Rat := ((55577808692951861743 : Rat) / 84328596357669722500)
def q11EdgeS005G009082P01LogArgument : Rat := ((12361546565565659896285172006089786998049 : Rat) / 7111312163654787188196850393227006250000)
def q11EdgeS005G009082P01AtanArgument : Rat := ((7939686956135980249 : Rat) / 13756374215625000000)
theorem q11EdgeS005G009082P01U_exact : q11EdgeS005G009082X - pinnedEdge 1 = q11EdgeS005G009082P01U := by
  have hBridge1 : q11EdgeS005G009082X = N3.frac (174402064654156015361) (168657192715339445000) := by simp only [q11EdgeS005G009082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (168657192715339445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (84328596357669722500 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((174402064654156015361 : Int) * 32 - (12 : Int) * 168657192715339445000) * (84328596357669722500 : Int) = (55577808692951861743 : Int) * 168657192715339445000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G009082X - pinnedEdge 1) = N3.frac (55577808692951861743) (84328596357669722500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G009082P01U = N3.frac (55577808692951861743) (84328596357669722500) := by simp only [q11EdgeS005G009082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (84328596357669722500 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (84328596357669722500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (55577808692951861743 : Int) * 84328596357669722500 = (55577808692951861743 : Int) * 84328596357669722500 := by decide +kernel
  have hBridge12 : (q11EdgeS005G009082X - pinnedEdge 1) = q11EdgeS005G009082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G009082P01LogArgument_exact : q11EdgeS005G009082P01U ^ 2 + q11EdgeS005G009082Y ^ 2 = q11EdgeS005G009082P01LogArgument := by
  have hBridge1 : q11EdgeS005G009082P01U = N3.frac (55577808692951861743) (84328596357669722500) := by simp only [q11EdgeS005G009082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (84328596357669722500 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (84328596357669722500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (7111312163654787188196850393227006250000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (55577808692951861743 : Int) * (55577808692951861743 : Int) * (7111312163654787188196850393227006250000 : Int) = (3088892819110355530572281381089786998049 : Int) * 84328596357669722500 * 84328596357669722500 := by decide +kernel
  have hBridge6 : (q11EdgeS005G009082P01U * q11EdgeS005G009082P01U) = N3.frac (3088892819110355530572281381089786998049) (7111312163654787188196850393227006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082P01U ^ 2) = (q11EdgeS005G009082P01U * q11EdgeS005G009082P01U) := pow_two q11EdgeS005G009082P01U
  have hBridge8 : (q11EdgeS005G009082P01U ^ 2) = N3.frac (3088892819110355530572281381089786998049) (7111312163654787188196850393227006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082Y = N3.frac (38517847803750000) (33731438543067889) := by simp only [q11EdgeS005G009082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (33731438543067889 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (33731438543067889 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1137809946184765950111496062916321 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (38517847803750000 : Int) * (38517847803750000 : Int) * (1137809946184765950111496062916321 : Int) = (1483624599432848698514062500000000 : Int) * 33731438543067889 * 33731438543067889 := by decide +kernel
  have hBridge14 : (q11EdgeS005G009082Y * q11EdgeS005G009082Y) = N3.frac (1483624599432848698514062500000000) (1137809946184765950111496062916321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G009082Y ^ 2) = (q11EdgeS005G009082Y * q11EdgeS005G009082Y) := pow_two q11EdgeS005G009082Y
  have hBridge16 : (q11EdgeS005G009082Y ^ 2) = N3.frac (1483624599432848698514062500000000) (1137809946184765950111496062916321) := hBridge15.trans hBridge14
  have hInt17 : (7111312163654787188196850393227006250000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1137809946184765950111496062916321 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (7111312163654787188196850393227006250000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((3088892819110355530572281381089786998049 : Int) * 1137809946184765950111496062916321 + (1483624599432848698514062500000000 : Int) * 7111312163654787188196850393227006250000) * (7111312163654787188196850393227006250000 : Int) = (12361546565565659896285172006089786998049 : Int) * 7111312163654787188196850393227006250000 * 1137809946184765950111496062916321 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G009082P01U ^ 2) + (q11EdgeS005G009082Y ^ 2)) = N3.frac (12361546565565659896285172006089786998049) (7111312163654787188196850393227006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G009082P01LogArgument = N3.frac (12361546565565659896285172006089786998049) (7111312163654787188196850393227006250000) := by simp only [q11EdgeS005G009082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (7111312163654787188196850393227006250000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (7111312163654787188196850393227006250000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (12361546565565659896285172006089786998049 : Int) * 7111312163654787188196850393227006250000 = (12361546565565659896285172006089786998049 : Int) * 7111312163654787188196850393227006250000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G009082P01U ^ 2) + (q11EdgeS005G009082Y ^ 2)) = q11EdgeS005G009082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G009082P01AtanArgument_exact : q11EdgeS005G009082P01U / q11EdgeS005G009082Y = q11EdgeS005G009082P01AtanArgument := by
  have hBridge1 : q11EdgeS005G009082P01U = N3.frac (55577808692951861743) (84328596357669722500) := by simp only [q11EdgeS005G009082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G009082Y = N3.frac (38517847803750000) (33731438543067889) := by simp only [q11EdgeS005G009082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (84328596357669722500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (33731438543067889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (13756374215625000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (38517847803750000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (55577808692951861743 : Int) * 33731438543067889 * (13756374215625000000 : Int) = (7939686956135980249 : Int) * 84328596357669722500 * (38517847803750000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G009082P01U / q11EdgeS005G009082Y) = N3.frac (7939686956135980249) (13756374215625000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G009082P01AtanArgument = N3.frac (7939686956135980249) (13756374215625000000) := by simp only [q11EdgeS005G009082P01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (13756374215625000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (13756374215625000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (7939686956135980249 : Int) * 13756374215625000000 = (7939686956135980249 : Int) * 13756374215625000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G009082P01U / q11EdgeS005G009082Y) = q11EdgeS005G009082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G009082P01LogK : Int := 1
def q11EdgeS005G009082P01LogDown : Rat := ((119454608669 : Rat) / 137438953472)
def q11EdgeS005G009082P01LogUp : Rat := ((955636869353 : Rat) / 1099511627776)
def q11EdgeS005G009082P01LogY : Rat := ((-17984344803 : Rat) / 256893562141)
theorem q11EdgeS005G009082P01LogK_exact : logRed q11EdgeS005G009082P01LogArgument = q11EdgeS005G009082P01LogK := by
  have hBridge1 : q11EdgeS005G009082P01LogArgument = N3.frac (12361546565565659896285172006089786998049) (7111312163654787188196850393227006250000) := by simp only [q11EdgeS005G009082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (7111312163654787188196850393227006250000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (1763777360412460582507486457371030324449 : Int) * 12361546565565659896285172006089786998049 + (-3065962437067827575321356274372169247712 : Int) * 7111312163654787188196850393227006250000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G009082P01LogArgument.num = (12361546565565659896285172006089786998049 : Int) ∧ q11EdgeS005G009082P01LogArgument.den = (7111312163654787188196850393227006250000 : Nat) := N3.canonical hInt2 (1763777360412460582507486457371030324449) (-3065962437067827575321356274372169247712) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 133 ≤ 12361546565565659896285172006089786998049 := by decide +kernel
  have hInt6 : (12361546565565659896285172006089786998049 : Nat) < 2 ^ (133 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 12361546565565659896285172006089786998049 = 133 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 7111312163654787188196850393227006250000 := by decide +kernel
  have hInt9 : (7111312163654787188196850393227006250000 : Nat) < 2 ^ (132 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 7111312163654787188196850393227006250000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (7111312163654787188196850393227006250000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (14222624327309574376393700786454012500000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (12361546565565659896285172006089786998049 : Int) * 1 * (14222624327309574376393700786454012500000 : Int) = (12361546565565659896285172006089786998049 : Int) * 7111312163654787188196850393227006250000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G009082P01LogArgument / pow2z (1 : Int)) = N3.frac (12361546565565659896285172006089786998049) (14222624327309574376393700786454012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (14222624327309574376393700786454012500000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (12361546565565659896285172006089786998049 : Int) * 3 ≤ (4 : Int) * 14222624327309574376393700786454012500000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G009082P01LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (14222624327309574376393700786454012500000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 14222624327309574376393700786454012500000 ≤ (12361546565565659896285172006089786998049 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G009082P01LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (133 : Int) - 132 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G009082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G009082P01LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 12361546565565659896285172006089786998049 : Int) - (Nat.log2 7111312163654787188196850393227006250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G009082P01LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS005G009082P01LogDown_exact : rdn (q11EdgeS005G009082P01LogArgument / pow2z q11EdgeS005G009082P01LogK) = q11EdgeS005G009082P01LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G009082P01LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G009082P01LogK]
  have hBridge8 : pow2z q11EdgeS005G009082P01LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082P01LogArgument = N3.frac (12361546565565659896285172006089786998049) (7111312163654787188196850393227006250000) := by simp only [q11EdgeS005G009082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (7111312163654787188196850393227006250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (14222624327309574376393700786454012500000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (12361546565565659896285172006089786998049 : Int) * 1 * (14222624327309574376393700786454012500000 : Int) = (12361546565565659896285172006089786998049 : Int) * 7111312163654787188196850393227006250000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G009082P01LogArgument / pow2z q11EdgeS005G009082P01LogK) = N3.frac (12361546565565659896285172006089786998049) (14222624327309574376393700786454012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (14222624327309574376393700786454012500000 : Nat) := by decide +kernel
  have hInt17 : (955636869352 : Int) * 14222624327309574376393700786454012500000 ≤ (12361546565565659896285172006089786998049 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (12361546565565659896285172006089786998049 : Int) * 1099511627776 < ((955636869352 : Int)+1) * 14222624327309574376393700786454012500000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G009082P01LogArgument / pow2z q11EdgeS005G009082P01LogK)) = N3.frac (955636869352) 1099511627776 := root129_rdn_cert (955636869352 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G009082P01LogDown = N3.frac (119454608669) (137438953472) := by simp only [q11EdgeS005G009082P01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (955636869352 : Int) * 137438953472 = (119454608669 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G009082P01LogArgument / pow2z q11EdgeS005G009082P01LogK)) = q11EdgeS005G009082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G009082P01LogUp_exact : rup (q11EdgeS005G009082P01LogArgument / pow2z q11EdgeS005G009082P01LogK) = q11EdgeS005G009082P01LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G009082P01LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G009082P01LogK]
  have hBridge8 : pow2z q11EdgeS005G009082P01LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082P01LogArgument = N3.frac (12361546565565659896285172006089786998049) (7111312163654787188196850393227006250000) := by simp only [q11EdgeS005G009082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (7111312163654787188196850393227006250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (14222624327309574376393700786454012500000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (12361546565565659896285172006089786998049 : Int) * 1 * (14222624327309574376393700786454012500000 : Int) = (12361546565565659896285172006089786998049 : Int) * 7111312163654787188196850393227006250000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G009082P01LogArgument / pow2z q11EdgeS005G009082P01LogK) = N3.frac (12361546565565659896285172006089786998049) (14222624327309574376393700786454012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (14222624327309574376393700786454012500000 : Nat) := by decide +kernel
  have hInt17 : ((955636869353 : Int)-1) * 14222624327309574376393700786454012500000 < (12361546565565659896285172006089786998049 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (12361546565565659896285172006089786998049 : Int) * 1099511627776 ≤ (955636869353 : Int) * 14222624327309574376393700786454012500000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G009082P01LogArgument / pow2z q11EdgeS005G009082P01LogK)) = N3.frac (955636869353) 1099511627776 := root129_rup_cert (955636869353 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G009082P01LogUp = N3.frac (955636869353) (1099511627776) := by simp only [q11EdgeS005G009082P01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (955636869353 : Int) * 1099511627776 = (955636869353 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G009082P01LogArgument / pow2z q11EdgeS005G009082P01LogK)) = q11EdgeS005G009082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G009082P01LogY_exact : logCoordinate q11EdgeS005G009082P01LogDown = q11EdgeS005G009082P01LogY := by
  have hBridge1 : q11EdgeS005G009082P01LogDown = N3.frac (119454608669) (137438953472) := by simp only [q11EdgeS005G009082P01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((119454608669 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-17984344803 : Int) * 137438953472 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G009082P01LogDown - (1 : Rat)) = N3.frac (-17984344803) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((119454608669 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (256893562141 : Int) * 137438953472 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G009082P01LogDown + (1 : Rat)) = N3.frac (256893562141) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (256893562141 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (256893562141 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-17984344803 : Int) * 137438953472 * (256893562141 : Int) = (-17984344803 : Int) * 137438953472 * (256893562141 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G009082P01LogDown - (1 : Rat)) / (q11EdgeS005G009082P01LogDown + (1 : Rat))) = N3.frac (-17984344803) (256893562141) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G009082P01LogDown = ((q11EdgeS005G009082P01LogDown - (1 : Rat)) / (q11EdgeS005G009082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G009082P01LogDown = N3.frac (-17984344803) (256893562141) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G009082P01LogY = N3.frac (-17984344803) (256893562141) := by simp only [q11EdgeS005G009082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (256893562141 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (256893562141 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-17984344803 : Int) * 256893562141 = (-17984344803 : Int) * 256893562141 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G009082P01LogDown = q11EdgeS005G009082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G009082P01LogH0 : Rat := ((482729609429690121252957302786345767286288745148205298064716566820966091468765210820634571174353290383525969999537132 : Rat) / 481939960295666226475257364752227048724470433362959188389778253925972939890292360272176077227673448646368585192609385)
def q11EdgeS005G009082P01LogH1 : Rat := ((7324300890227291590150352442328718663238747805554700459409395568282344183679164694436700592449 : Rat) / 21908253154687558896268083426454167229639250827299421112629483022384962017183426112952028358755)
def q11EdgeS005G009082P01LogH2 : Rat := ((22209231320573321782731644579247662185260742832443227069388086143073632 : Rat) / 110657296166891537860014921843635601952207170445707731335275609372533785)
def q11EdgeS005G009082P01LogH3 : Rat := ((48091077664208961986770970603583729034813990375 : Rat) / 335354090766853181582059069991669002358068786397)
def q11EdgeS005G009082P01LogH4 : Rat := ((728848254886348851521972 : Rat) / 6533435924679691021884219)
def q11EdgeS005G009082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G009082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G009082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G009082P01LogP1 : Rat := ((323436657993193108809 : Rat) / 65994302269491828503881)
def q11EdgeS005G009082P01LogP2 : Rat := ((104611271733805767723672974411686113398481 : Rat) / 4355247932037054306260507402489207822832062161)
def q11EdgeS005G009082P01LogP3 : Rat := ((33835120117999925589624904551412010970926042303748852608319129 : Rat) / 287421548485432565870168628165287277797940702456383717753962621746841)
def q11EdgeS005G009082P01LogP4 : Rat := ((10943518173764149595879318027643016765710432063801557924499440670134957147493107361 : Rat) / 18968184549513038005426912057536075523497186863462702262016868417649317763795174123767989921)
def q11EdgeS005G009082P01LogP5 : Rat := ((3539534944810048488047713596984211819957900397136839019421620638609379462976414946288606217771191843049 : Rat) / 1251792104664068120714954194161628697985637489254439450363060399807721921792967169538119681110840126354204117383401)
def q11EdgeS005G009082P01LogP6 : Rat := ((1144815353399483298556041240128157499340278249543462470921599921152757353519032403492325829015281846585214536831978707318641 : Rat) / 82611146533763863299676444263902142561587031714144226622184065985824157945808523397758360485148357671712164797000292167364037218293479281)
theorem q11EdgeS005G009082P01LogH6_exact : hsum (q11EdgeS005G009082P01LogY ^ 2) 6 0 = q11EdgeS005G009082P01LogH6 := by
  have hBridge1 : q11EdgeS005G009082P01LogY = N3.frac (-17984344803) (256893562141) := by simp only [q11EdgeS005G009082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (256893562141 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (256893562141 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (65994302269491828503881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-17984344803 : Int) * (-17984344803 : Int) * (65994302269491828503881 : Int) = (323436657993193108809 : Int) * 256893562141 * 256893562141 := by decide +kernel
  have hBridge6 : (q11EdgeS005G009082P01LogY * q11EdgeS005G009082P01LogY) = N3.frac (323436657993193108809) (65994302269491828503881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082P01LogY ^ 2) = (q11EdgeS005G009082P01LogY * q11EdgeS005G009082P01LogY) := pow_two q11EdgeS005G009082P01LogY
  have hBridge8 : (q11EdgeS005G009082P01LogY ^ 2) = N3.frac (323436657993193108809) (65994302269491828503881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082P01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G009082P01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G009082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G009082P01LogH5_exact : hsum (q11EdgeS005G009082P01LogY ^ 2) 5 1 = q11EdgeS005G009082P01LogH5 := by
  have hBridge1 : q11EdgeS005G009082P01LogY = N3.frac (-17984344803) (256893562141) := by simp only [q11EdgeS005G009082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (256893562141 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (256893562141 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (65994302269491828503881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-17984344803 : Int) * (-17984344803 : Int) * (65994302269491828503881 : Int) = (323436657993193108809 : Int) * 256893562141 * 256893562141 := by decide +kernel
  have hBridge6 : (q11EdgeS005G009082P01LogY * q11EdgeS005G009082P01LogY) = N3.frac (323436657993193108809) (65994302269491828503881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082P01LogY ^ 2) = (q11EdgeS005G009082P01LogY * q11EdgeS005G009082P01LogY) := pow_two q11EdgeS005G009082P01LogY
  have hBridge8 : (q11EdgeS005G009082P01LogY ^ 2) = N3.frac (323436657993193108809) (65994302269491828503881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082P01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G009082P01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G009082P01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G009082P01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (65994302269491828503881 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (323436657993193108809 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 65994302269491828503881 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G009082P01LogY ^ 2) * q11EdgeS005G009082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G009082P01LogY ^ 2) * q11EdgeS005G009082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G009082P01LogY ^ 2) * q11EdgeS005G009082P01LogH6)) = q11EdgeS005G009082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G009082P01LogY ^ 2) 5 0 q11EdgeS005G009082P01LogH6 q11EdgeS005G009082P01LogH5 q11EdgeS005G009082P01LogH6_exact hBridge32
theorem q11EdgeS005G009082P01LogH4_exact : hsum (q11EdgeS005G009082P01LogY ^ 2) 4 2 = q11EdgeS005G009082P01LogH4 := by
  have hBridge1 : q11EdgeS005G009082P01LogY = N3.frac (-17984344803) (256893562141) := by simp only [q11EdgeS005G009082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (256893562141 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (256893562141 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (65994302269491828503881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-17984344803 : Int) * (-17984344803 : Int) * (65994302269491828503881 : Int) = (323436657993193108809 : Int) * 256893562141 * 256893562141 := by decide +kernel
  have hBridge6 : (q11EdgeS005G009082P01LogY * q11EdgeS005G009082P01LogY) = N3.frac (323436657993193108809) (65994302269491828503881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082P01LogY ^ 2) = (q11EdgeS005G009082P01LogY * q11EdgeS005G009082P01LogY) := pow_two q11EdgeS005G009082P01LogY
  have hBridge8 : (q11EdgeS005G009082P01LogY ^ 2) = N3.frac (323436657993193108809) (65994302269491828503881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082P01LogH4 = N3.frac (728848254886348851521972) (6533435924679691021884219) := by simp only [q11EdgeS005G009082P01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G009082P01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G009082P01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (65994302269491828503881 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (725937324964410113542691 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (323436657993193108809 : Int) * (1 : Int) * (725937324964410113542691 : Int) = (323436657993193108809 : Int) * 65994302269491828503881 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G009082P01LogY ^ 2) * q11EdgeS005G009082P01LogH5) = N3.frac (323436657993193108809) (725937324964410113542691) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (725937324964410113542691 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (6533435924679691021884219 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 725937324964410113542691 + (323436657993193108809 : Int) * 9) * (6533435924679691021884219 : Int) = (728848254886348851521972 : Int) * 9 * 725937324964410113542691 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G009082P01LogY ^ 2) * q11EdgeS005G009082P01LogH5)) = N3.frac (728848254886348851521972) (6533435924679691021884219) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6533435924679691021884219 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (6533435924679691021884219 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (728848254886348851521972 : Int) * 6533435924679691021884219 = (728848254886348851521972 : Int) * 6533435924679691021884219 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G009082P01LogY ^ 2) * q11EdgeS005G009082P01LogH5)) = q11EdgeS005G009082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G009082P01LogY ^ 2) 4 1 q11EdgeS005G009082P01LogH5 q11EdgeS005G009082P01LogH4 q11EdgeS005G009082P01LogH5_exact hBridge32
theorem q11EdgeS005G009082P01LogH3_exact : hsum (q11EdgeS005G009082P01LogY ^ 2) 3 3 = q11EdgeS005G009082P01LogH3 := by
  have hBridge1 : q11EdgeS005G009082P01LogY = N3.frac (-17984344803) (256893562141) := by simp only [q11EdgeS005G009082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (256893562141 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (256893562141 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (65994302269491828503881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-17984344803 : Int) * (-17984344803 : Int) * (65994302269491828503881 : Int) = (323436657993193108809 : Int) * 256893562141 * 256893562141 := by decide +kernel
  have hBridge6 : (q11EdgeS005G009082P01LogY * q11EdgeS005G009082P01LogY) = N3.frac (323436657993193108809) (65994302269491828503881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082P01LogY ^ 2) = (q11EdgeS005G009082P01LogY * q11EdgeS005G009082P01LogY) := pow_two q11EdgeS005G009082P01LogY
  have hBridge8 : (q11EdgeS005G009082P01LogY ^ 2) = N3.frac (323436657993193108809) (65994302269491828503881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082P01LogH3 = N3.frac (48091077664208961986770970603583729034813990375) (335354090766853181582059069991669002358068786397) := by simp only [q11EdgeS005G009082P01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G009082P01LogH4 = N3.frac (728848254886348851521972) (6533435924679691021884219) := by simp only [q11EdgeS005G009082P01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (65994302269491828503881 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (6533435924679691021884219 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (47907727252407597368865581427381286051152683771 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (323436657993193108809 : Int) * (728848254886348851521972 : Int) * (47907727252407597368865581427381286051152683771 : Int) = (26192915971623516843627025171777569094472372 : Int) * 65994302269491828503881 * 6533435924679691021884219 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G009082P01LogY ^ 2) * q11EdgeS005G009082P01LogH4) = N3.frac (26192915971623516843627025171777569094472372) (47907727252407597368865581427381286051152683771) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (47907727252407597368865581427381286051152683771 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (335354090766853181582059069991669002358068786397 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 47907727252407597368865581427381286051152683771 + (26192915971623516843627025171777569094472372 : Int) * 7) * (335354090766853181582059069991669002358068786397 : Int) = (48091077664208961986770970603583729034813990375 : Int) * 7 * 47907727252407597368865581427381286051152683771 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G009082P01LogY ^ 2) * q11EdgeS005G009082P01LogH4)) = N3.frac (48091077664208961986770970603583729034813990375) (335354090766853181582059069991669002358068786397) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (335354090766853181582059069991669002358068786397 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (335354090766853181582059069991669002358068786397 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (48091077664208961986770970603583729034813990375 : Int) * 335354090766853181582059069991669002358068786397 = (48091077664208961986770970603583729034813990375 : Int) * 335354090766853181582059069991669002358068786397 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G009082P01LogY ^ 2) * q11EdgeS005G009082P01LogH4)) = q11EdgeS005G009082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G009082P01LogY ^ 2) 3 2 q11EdgeS005G009082P01LogH4 q11EdgeS005G009082P01LogH3 q11EdgeS005G009082P01LogH4_exact hBridge32
theorem q11EdgeS005G009082P01LogH2_exact : hsum (q11EdgeS005G009082P01LogY ^ 2) 2 4 = q11EdgeS005G009082P01LogH2 := by
  have hBridge1 : q11EdgeS005G009082P01LogY = N3.frac (-17984344803) (256893562141) := by simp only [q11EdgeS005G009082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (256893562141 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (256893562141 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (65994302269491828503881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-17984344803 : Int) * (-17984344803 : Int) * (65994302269491828503881 : Int) = (323436657993193108809 : Int) * 256893562141 * 256893562141 := by decide +kernel
  have hBridge6 : (q11EdgeS005G009082P01LogY * q11EdgeS005G009082P01LogY) = N3.frac (323436657993193108809) (65994302269491828503881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082P01LogY ^ 2) = (q11EdgeS005G009082P01LogY * q11EdgeS005G009082P01LogY) := pow_two q11EdgeS005G009082P01LogY
  have hBridge8 : (q11EdgeS005G009082P01LogY ^ 2) = N3.frac (323436657993193108809) (65994302269491828503881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082P01LogH2 = N3.frac (22209231320573321782731644579247662185260742832443227069388086143073632) (110657296166891537860014921843635601952207170445707731335275609372533785) := by simp only [q11EdgeS005G009082P01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G009082P01LogH3 = N3.frac (48091077664208961986770970603583729034813990375) (335354090766853181582059069991669002358068786397) := by simp only [q11EdgeS005G009082P01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (65994302269491828503881 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (335354090766853181582059069991669002358068786397 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (22131459233378307572002984368727120390441434089141546267055121874506757 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (323436657993193108809 : Int) * (48091077664208961986770970603583729034813990375 : Int) * (22131459233378307572002984368727120390441434089141546267055121874506757 : Int) = (15554417439002842145732042104108358963861748660336160466592853713375 : Int) * 65994302269491828503881 * 335354090766853181582059069991669002358068786397 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G009082P01LogY ^ 2) * q11EdgeS005G009082P01LogH3) = N3.frac (15554417439002842145732042104108358963861748660336160466592853713375) (22131459233378307572002984368727120390441434089141546267055121874506757) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (22131459233378307572002984368727120390441434089141546267055121874506757 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (110657296166891537860014921843635601952207170445707731335275609372533785 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 22131459233378307572002984368727120390441434089141546267055121874506757 + (15554417439002842145732042104108358963861748660336160466592853713375 : Int) * 5) * (110657296166891537860014921843635601952207170445707731335275609372533785 : Int) = (22209231320573321782731644579247662185260742832443227069388086143073632 : Int) * 5 * 22131459233378307572002984368727120390441434089141546267055121874506757 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G009082P01LogY ^ 2) * q11EdgeS005G009082P01LogH3)) = N3.frac (22209231320573321782731644579247662185260742832443227069388086143073632) (110657296166891537860014921843635601952207170445707731335275609372533785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (110657296166891537860014921843635601952207170445707731335275609372533785 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (110657296166891537860014921843635601952207170445707731335275609372533785 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (22209231320573321782731644579247662185260742832443227069388086143073632 : Int) * 110657296166891537860014921843635601952207170445707731335275609372533785 = (22209231320573321782731644579247662185260742832443227069388086143073632 : Int) * 110657296166891537860014921843635601952207170445707731335275609372533785 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G009082P01LogY ^ 2) * q11EdgeS005G009082P01LogH3)) = q11EdgeS005G009082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G009082P01LogY ^ 2) 2 3 q11EdgeS005G009082P01LogH3 q11EdgeS005G009082P01LogH2 q11EdgeS005G009082P01LogH3_exact hBridge32
theorem q11EdgeS005G009082P01LogH1_exact : hsum (q11EdgeS005G009082P01LogY ^ 2) 1 5 = q11EdgeS005G009082P01LogH1 := by
  have hBridge1 : q11EdgeS005G009082P01LogY = N3.frac (-17984344803) (256893562141) := by simp only [q11EdgeS005G009082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (256893562141 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (256893562141 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (65994302269491828503881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-17984344803 : Int) * (-17984344803 : Int) * (65994302269491828503881 : Int) = (323436657993193108809 : Int) * 256893562141 * 256893562141 := by decide +kernel
  have hBridge6 : (q11EdgeS005G009082P01LogY * q11EdgeS005G009082P01LogY) = N3.frac (323436657993193108809) (65994302269491828503881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082P01LogY ^ 2) = (q11EdgeS005G009082P01LogY * q11EdgeS005G009082P01LogY) := pow_two q11EdgeS005G009082P01LogY
  have hBridge8 : (q11EdgeS005G009082P01LogY ^ 2) = N3.frac (323436657993193108809) (65994302269491828503881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082P01LogH1 = N3.frac (7324300890227291590150352442328718663238747805554700459409395568282344183679164694436700592449) (21908253154687558896268083426454167229639250827299421112629483022384962017183426112952028358755) := by simp only [q11EdgeS005G009082P01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G009082P01LogH2 = N3.frac (22209231320573321782731644579247662185260742832443227069388086143073632) (110657296166891537860014921843635601952207170445707731335275609372533785) := by simp only [q11EdgeS005G009082P01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (65994302269491828503881 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (110657296166891537860014921843635601952207170445707731335275609372533785 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (7302751051562519632089361142151389076546416942433140370876494340794987339061142037650676119585 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (323436657993193108809 : Int) * (22209231320573321782731644579247662185260742832443227069388086143073632 : Int) * (7302751051562519632089361142151389076546416942433140370876494340794987339061142037650676119585 : Int) = (7183279554923986020330433392443195564110287707186696177633742495785614872674218928674824288 : Int) * 65994302269491828503881 * 110657296166891537860014921843635601952207170445707731335275609372533785 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G009082P01LogY ^ 2) * q11EdgeS005G009082P01LogH2) = N3.frac (7183279554923986020330433392443195564110287707186696177633742495785614872674218928674824288) (7302751051562519632089361142151389076546416942433140370876494340794987339061142037650676119585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (7302751051562519632089361142151389076546416942433140370876494340794987339061142037650676119585 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (21908253154687558896268083426454167229639250827299421112629483022384962017183426112952028358755 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 7302751051562519632089361142151389076546416942433140370876494340794987339061142037650676119585 + (7183279554923986020330433392443195564110287707186696177633742495785614872674218928674824288 : Int) * 3) * (21908253154687558896268083426454167229639250827299421112629483022384962017183426112952028358755 : Int) = (7324300890227291590150352442328718663238747805554700459409395568282344183679164694436700592449 : Int) * 3 * 7302751051562519632089361142151389076546416942433140370876494340794987339061142037650676119585 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G009082P01LogY ^ 2) * q11EdgeS005G009082P01LogH2)) = N3.frac (7324300890227291590150352442328718663238747805554700459409395568282344183679164694436700592449) (21908253154687558896268083426454167229639250827299421112629483022384962017183426112952028358755) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (21908253154687558896268083426454167229639250827299421112629483022384962017183426112952028358755 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (21908253154687558896268083426454167229639250827299421112629483022384962017183426112952028358755 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (7324300890227291590150352442328718663238747805554700459409395568282344183679164694436700592449 : Int) * 21908253154687558896268083426454167229639250827299421112629483022384962017183426112952028358755 = (7324300890227291590150352442328718663238747805554700459409395568282344183679164694436700592449 : Int) * 21908253154687558896268083426454167229639250827299421112629483022384962017183426112952028358755 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G009082P01LogY ^ 2) * q11EdgeS005G009082P01LogH2)) = q11EdgeS005G009082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G009082P01LogY ^ 2) 1 4 q11EdgeS005G009082P01LogH2 q11EdgeS005G009082P01LogH1 q11EdgeS005G009082P01LogH2_exact hBridge32
theorem q11EdgeS005G009082P01LogH0_exact : hsum (q11EdgeS005G009082P01LogY ^ 2) 0 6 = q11EdgeS005G009082P01LogH0 := by
  have hBridge1 : q11EdgeS005G009082P01LogY = N3.frac (-17984344803) (256893562141) := by simp only [q11EdgeS005G009082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (256893562141 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (256893562141 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (65994302269491828503881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-17984344803 : Int) * (-17984344803 : Int) * (65994302269491828503881 : Int) = (323436657993193108809 : Int) * 256893562141 * 256893562141 := by decide +kernel
  have hBridge6 : (q11EdgeS005G009082P01LogY * q11EdgeS005G009082P01LogY) = N3.frac (323436657993193108809) (65994302269491828503881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082P01LogY ^ 2) = (q11EdgeS005G009082P01LogY * q11EdgeS005G009082P01LogY) := pow_two q11EdgeS005G009082P01LogY
  have hBridge8 : (q11EdgeS005G009082P01LogY ^ 2) = N3.frac (323436657993193108809) (65994302269491828503881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082P01LogH0 = N3.frac (482729609429690121252957302786345767286288745148205298064716566820966091468765210820634571174353290383525969999537132) (481939960295666226475257364752227048724470433362959188389778253925972939890292360272176077227673448646368585192609385) := by simp only [q11EdgeS005G009082P01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G009082P01LogH1 = N3.frac (7324300890227291590150352442328718663238747805554700459409395568282344183679164694436700592449) (21908253154687558896268083426454167229639250827299421112629483022384962017183426112952028358755) := by simp only [q11EdgeS005G009082P01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (65994302269491828503881 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (21908253154687558896268083426454167229639250827299421112629483022384962017183426112952028358755 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (481939960295666226475257364752227048724470433362959188389778253925972939890292360272176077227673448646368585192609385 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (323436657993193108809 : Int) * (7324300890227291590150352442328718663238747805554700459409395568282344183679164694436700592449 : Int) * (481939960295666226475257364752227048724470433362959188389778253925972939890292360272176077227673448646368585192609385 : Int) = (789649134023894777699938034118718561818311785246109674938312894993151578472850548458493946679841737157384806927747 : Int) * 65994302269491828503881 * 21908253154687558896268083426454167229639250827299421112629483022384962017183426112952028358755 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G009082P01LogY ^ 2) * q11EdgeS005G009082P01LogH1) = N3.frac (789649134023894777699938034118718561818311785246109674938312894993151578472850548458493946679841737157384806927747) (481939960295666226475257364752227048724470433362959188389778253925972939890292360272176077227673448646368585192609385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (481939960295666226475257364752227048724470433362959188389778253925972939890292360272176077227673448646368585192609385 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (481939960295666226475257364752227048724470433362959188389778253925972939890292360272176077227673448646368585192609385 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 481939960295666226475257364752227048724470433362959188389778253925972939890292360272176077227673448646368585192609385 + (789649134023894777699938034118718561818311785246109674938312894993151578472850548458493946679841737157384806927747 : Int) * 1) * (481939960295666226475257364752227048724470433362959188389778253925972939890292360272176077227673448646368585192609385 : Int) = (482729609429690121252957302786345767286288745148205298064716566820966091468765210820634571174353290383525969999537132 : Int) * 1 * 481939960295666226475257364752227048724470433362959188389778253925972939890292360272176077227673448646368585192609385 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G009082P01LogY ^ 2) * q11EdgeS005G009082P01LogH1)) = N3.frac (482729609429690121252957302786345767286288745148205298064716566820966091468765210820634571174353290383525969999537132) (481939960295666226475257364752227048724470433362959188389778253925972939890292360272176077227673448646368585192609385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (481939960295666226475257364752227048724470433362959188389778253925972939890292360272176077227673448646368585192609385 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (481939960295666226475257364752227048724470433362959188389778253925972939890292360272176077227673448646368585192609385 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (482729609429690121252957302786345767286288745148205298064716566820966091468765210820634571174353290383525969999537132 : Int) * 481939960295666226475257364752227048724470433362959188389778253925972939890292360272176077227673448646368585192609385 = (482729609429690121252957302786345767286288745148205298064716566820966091468765210820634571174353290383525969999537132 : Int) * 481939960295666226475257364752227048724470433362959188389778253925972939890292360272176077227673448646368585192609385 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G009082P01LogY ^ 2) * q11EdgeS005G009082P01LogH1)) = q11EdgeS005G009082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G009082P01LogY ^ 2) 0 5 q11EdgeS005G009082P01LogH1 q11EdgeS005G009082P01LogH0 q11EdgeS005G009082P01LogH1_exact hBridge32
theorem q11EdgeS005G009082P01LogP0_exact : (q11EdgeS005G009082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G009082P01LogP0 := by
  have hBridge1 : q11EdgeS005G009082P01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G009082P01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G009082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G009082P01LogP1_exact : (q11EdgeS005G009082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G009082P01LogP1 := by
  have hBridge1 : q11EdgeS005G009082P01LogP1 = N3.frac (323436657993193108809) (65994302269491828503881) := by simp only [q11EdgeS005G009082P01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G009082P01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G009082P01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G009082P01LogY = N3.frac (-17984344803) (256893562141) := by simp only [q11EdgeS005G009082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (256893562141 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (256893562141 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (65994302269491828503881 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-17984344803 : Int) * (-17984344803 : Int) * (65994302269491828503881 : Int) = (323436657993193108809 : Int) * 256893562141 * 256893562141 := by decide +kernel
  have hBridge8 : (q11EdgeS005G009082P01LogY * q11EdgeS005G009082P01LogY) = N3.frac (323436657993193108809) (65994302269491828503881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082P01LogY ^ 2) = (q11EdgeS005G009082P01LogY * q11EdgeS005G009082P01LogY) := pow_two q11EdgeS005G009082P01LogY
  have hBridge10 : (q11EdgeS005G009082P01LogY ^ 2) = N3.frac (323436657993193108809) (65994302269491828503881) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (65994302269491828503881 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (65994302269491828503881 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (323436657993193108809 : Int) * (65994302269491828503881 : Int) = (323436657993193108809 : Int) * 1 * 65994302269491828503881 := by decide +kernel
  have hBridge15 : (q11EdgeS005G009082P01LogP0 * (q11EdgeS005G009082P01LogY ^ 2)) = N3.frac (323436657993193108809) (65994302269491828503881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (65994302269491828503881 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (65994302269491828503881 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (323436657993193108809 : Int) * 65994302269491828503881 = (323436657993193108809 : Int) * 65994302269491828503881 := by decide +kernel
  have hBridge19 : (q11EdgeS005G009082P01LogP0 * (q11EdgeS005G009082P01LogY ^ 2)) = q11EdgeS005G009082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082P01LogY ^ 2) 0 q11EdgeS005G009082P01LogP0 q11EdgeS005G009082P01LogP1 q11EdgeS005G009082P01LogP0_exact hBridge19
theorem q11EdgeS005G009082P01LogP2_exact : (q11EdgeS005G009082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G009082P01LogP2 := by
  have hBridge1 : q11EdgeS005G009082P01LogP2 = N3.frac (104611271733805767723672974411686113398481) (4355247932037054306260507402489207822832062161) := by simp only [q11EdgeS005G009082P01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G009082P01LogP1 = N3.frac (323436657993193108809) (65994302269491828503881) := by simp only [q11EdgeS005G009082P01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G009082P01LogY = N3.frac (-17984344803) (256893562141) := by simp only [q11EdgeS005G009082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (256893562141 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (256893562141 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (65994302269491828503881 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-17984344803 : Int) * (-17984344803 : Int) * (65994302269491828503881 : Int) = (323436657993193108809 : Int) * 256893562141 * 256893562141 := by decide +kernel
  have hBridge8 : (q11EdgeS005G009082P01LogY * q11EdgeS005G009082P01LogY) = N3.frac (323436657993193108809) (65994302269491828503881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082P01LogY ^ 2) = (q11EdgeS005G009082P01LogY * q11EdgeS005G009082P01LogY) := pow_two q11EdgeS005G009082P01LogY
  have hBridge10 : (q11EdgeS005G009082P01LogY ^ 2) = N3.frac (323436657993193108809) (65994302269491828503881) := hBridge9.trans hBridge8
  have hInt11 : (65994302269491828503881 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (65994302269491828503881 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4355247932037054306260507402489207822832062161 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (323436657993193108809 : Int) * (323436657993193108809 : Int) * (4355247932037054306260507402489207822832062161 : Int) = (104611271733805767723672974411686113398481 : Int) * 65994302269491828503881 * 65994302269491828503881 := by decide +kernel
  have hBridge15 : (q11EdgeS005G009082P01LogP1 * (q11EdgeS005G009082P01LogY ^ 2)) = N3.frac (104611271733805767723672974411686113398481) (4355247932037054306260507402489207822832062161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4355247932037054306260507402489207822832062161 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4355247932037054306260507402489207822832062161 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (104611271733805767723672974411686113398481 : Int) * 4355247932037054306260507402489207822832062161 = (104611271733805767723672974411686113398481 : Int) * 4355247932037054306260507402489207822832062161 := by decide +kernel
  have hBridge19 : (q11EdgeS005G009082P01LogP1 * (q11EdgeS005G009082P01LogY ^ 2)) = q11EdgeS005G009082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082P01LogY ^ 2) 1 q11EdgeS005G009082P01LogP1 q11EdgeS005G009082P01LogP2 q11EdgeS005G009082P01LogP1_exact hBridge19
theorem q11EdgeS005G009082P01LogP3_exact : (q11EdgeS005G009082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G009082P01LogP3 := by
  have hBridge1 : q11EdgeS005G009082P01LogP3 = N3.frac (33835120117999925589624904551412010970926042303748852608319129) (287421548485432565870168628165287277797940702456383717753962621746841) := by simp only [q11EdgeS005G009082P01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G009082P01LogP2 = N3.frac (104611271733805767723672974411686113398481) (4355247932037054306260507402489207822832062161) := by simp only [q11EdgeS005G009082P01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G009082P01LogY = N3.frac (-17984344803) (256893562141) := by simp only [q11EdgeS005G009082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (256893562141 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (256893562141 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (65994302269491828503881 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-17984344803 : Int) * (-17984344803 : Int) * (65994302269491828503881 : Int) = (323436657993193108809 : Int) * 256893562141 * 256893562141 := by decide +kernel
  have hBridge8 : (q11EdgeS005G009082P01LogY * q11EdgeS005G009082P01LogY) = N3.frac (323436657993193108809) (65994302269491828503881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082P01LogY ^ 2) = (q11EdgeS005G009082P01LogY * q11EdgeS005G009082P01LogY) := pow_two q11EdgeS005G009082P01LogY
  have hBridge10 : (q11EdgeS005G009082P01LogY ^ 2) = N3.frac (323436657993193108809) (65994302269491828503881) := hBridge9.trans hBridge8
  have hInt11 : (4355247932037054306260507402489207822832062161 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (65994302269491828503881 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (287421548485432565870168628165287277797940702456383717753962621746841 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (104611271733805767723672974411686113398481 : Int) * (323436657993193108809 : Int) * (287421548485432565870168628165287277797940702456383717753962621746841 : Int) = (33835120117999925589624904551412010970926042303748852608319129 : Int) * 4355247932037054306260507402489207822832062161 * 65994302269491828503881 := by decide +kernel
  have hBridge15 : (q11EdgeS005G009082P01LogP2 * (q11EdgeS005G009082P01LogY ^ 2)) = N3.frac (33835120117999925589624904551412010970926042303748852608319129) (287421548485432565870168628165287277797940702456383717753962621746841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (287421548485432565870168628165287277797940702456383717753962621746841 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (287421548485432565870168628165287277797940702456383717753962621746841 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (33835120117999925589624904551412010970926042303748852608319129 : Int) * 287421548485432565870168628165287277797940702456383717753962621746841 = (33835120117999925589624904551412010970926042303748852608319129 : Int) * 287421548485432565870168628165287277797940702456383717753962621746841 := by decide +kernel
  have hBridge19 : (q11EdgeS005G009082P01LogP2 * (q11EdgeS005G009082P01LogY ^ 2)) = q11EdgeS005G009082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082P01LogY ^ 2) 2 q11EdgeS005G009082P01LogP2 q11EdgeS005G009082P01LogP3 q11EdgeS005G009082P01LogP2_exact hBridge19
theorem q11EdgeS005G009082P01LogP4_exact : (q11EdgeS005G009082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G009082P01LogP4 := by
  have hBridge1 : q11EdgeS005G009082P01LogP4 = N3.frac (10943518173764149595879318027643016765710432063801557924499440670134957147493107361) (18968184549513038005426912057536075523497186863462702262016868417649317763795174123767989921) := by simp only [q11EdgeS005G009082P01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G009082P01LogP3 = N3.frac (33835120117999925589624904551412010970926042303748852608319129) (287421548485432565870168628165287277797940702456383717753962621746841) := by simp only [q11EdgeS005G009082P01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G009082P01LogY = N3.frac (-17984344803) (256893562141) := by simp only [q11EdgeS005G009082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (256893562141 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (256893562141 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (65994302269491828503881 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-17984344803 : Int) * (-17984344803 : Int) * (65994302269491828503881 : Int) = (323436657993193108809 : Int) * 256893562141 * 256893562141 := by decide +kernel
  have hBridge8 : (q11EdgeS005G009082P01LogY * q11EdgeS005G009082P01LogY) = N3.frac (323436657993193108809) (65994302269491828503881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082P01LogY ^ 2) = (q11EdgeS005G009082P01LogY * q11EdgeS005G009082P01LogY) := pow_two q11EdgeS005G009082P01LogY
  have hBridge10 : (q11EdgeS005G009082P01LogY ^ 2) = N3.frac (323436657993193108809) (65994302269491828503881) := hBridge9.trans hBridge8
  have hInt11 : (287421548485432565870168628165287277797940702456383717753962621746841 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (65994302269491828503881 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (18968184549513038005426912057536075523497186863462702262016868417649317763795174123767989921 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (33835120117999925589624904551412010970926042303748852608319129 : Int) * (323436657993193108809 : Int) * (18968184549513038005426912057536075523497186863462702262016868417649317763795174123767989921 : Int) = (10943518173764149595879318027643016765710432063801557924499440670134957147493107361 : Int) * 287421548485432565870168628165287277797940702456383717753962621746841 * 65994302269491828503881 := by decide +kernel
  have hBridge15 : (q11EdgeS005G009082P01LogP3 * (q11EdgeS005G009082P01LogY ^ 2)) = N3.frac (10943518173764149595879318027643016765710432063801557924499440670134957147493107361) (18968184549513038005426912057536075523497186863462702262016868417649317763795174123767989921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (18968184549513038005426912057536075523497186863462702262016868417649317763795174123767989921 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (18968184549513038005426912057536075523497186863462702262016868417649317763795174123767989921 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (10943518173764149595879318027643016765710432063801557924499440670134957147493107361 : Int) * 18968184549513038005426912057536075523497186863462702262016868417649317763795174123767989921 = (10943518173764149595879318027643016765710432063801557924499440670134957147493107361 : Int) * 18968184549513038005426912057536075523497186863462702262016868417649317763795174123767989921 := by decide +kernel
  have hBridge19 : (q11EdgeS005G009082P01LogP3 * (q11EdgeS005G009082P01LogY ^ 2)) = q11EdgeS005G009082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082P01LogY ^ 2) 3 q11EdgeS005G009082P01LogP3 q11EdgeS005G009082P01LogP4 q11EdgeS005G009082P01LogP3_exact hBridge19
theorem q11EdgeS005G009082P01LogP5_exact : (q11EdgeS005G009082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G009082P01LogP5 := by
  have hBridge1 : q11EdgeS005G009082P01LogP5 = N3.frac (3539534944810048488047713596984211819957900397136839019421620638609379462976414946288606217771191843049) (1251792104664068120714954194161628697985637489254439450363060399807721921792967169538119681110840126354204117383401) := by simp only [q11EdgeS005G009082P01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G009082P01LogP4 = N3.frac (10943518173764149595879318027643016765710432063801557924499440670134957147493107361) (18968184549513038005426912057536075523497186863462702262016868417649317763795174123767989921) := by simp only [q11EdgeS005G009082P01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G009082P01LogY = N3.frac (-17984344803) (256893562141) := by simp only [q11EdgeS005G009082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (256893562141 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (256893562141 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (65994302269491828503881 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-17984344803 : Int) * (-17984344803 : Int) * (65994302269491828503881 : Int) = (323436657993193108809 : Int) * 256893562141 * 256893562141 := by decide +kernel
  have hBridge8 : (q11EdgeS005G009082P01LogY * q11EdgeS005G009082P01LogY) = N3.frac (323436657993193108809) (65994302269491828503881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082P01LogY ^ 2) = (q11EdgeS005G009082P01LogY * q11EdgeS005G009082P01LogY) := pow_two q11EdgeS005G009082P01LogY
  have hBridge10 : (q11EdgeS005G009082P01LogY ^ 2) = N3.frac (323436657993193108809) (65994302269491828503881) := hBridge9.trans hBridge8
  have hInt11 : (18968184549513038005426912057536075523497186863462702262016868417649317763795174123767989921 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (65994302269491828503881 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1251792104664068120714954194161628697985637489254439450363060399807721921792967169538119681110840126354204117383401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (10943518173764149595879318027643016765710432063801557924499440670134957147493107361 : Int) * (323436657993193108809 : Int) * (1251792104664068120714954194161628697985637489254439450363060399807721921792967169538119681110840126354204117383401 : Int) = (3539534944810048488047713596984211819957900397136839019421620638609379462976414946288606217771191843049 : Int) * 18968184549513038005426912057536075523497186863462702262016868417649317763795174123767989921 * 65994302269491828503881 := by decide +kernel
  have hBridge15 : (q11EdgeS005G009082P01LogP4 * (q11EdgeS005G009082P01LogY ^ 2)) = N3.frac (3539534944810048488047713596984211819957900397136839019421620638609379462976414946288606217771191843049) (1251792104664068120714954194161628697985637489254439450363060399807721921792967169538119681110840126354204117383401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1251792104664068120714954194161628697985637489254439450363060399807721921792967169538119681110840126354204117383401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1251792104664068120714954194161628697985637489254439450363060399807721921792967169538119681110840126354204117383401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3539534944810048488047713596984211819957900397136839019421620638609379462976414946288606217771191843049 : Int) * 1251792104664068120714954194161628697985637489254439450363060399807721921792967169538119681110840126354204117383401 = (3539534944810048488047713596984211819957900397136839019421620638609379462976414946288606217771191843049 : Int) * 1251792104664068120714954194161628697985637489254439450363060399807721921792967169538119681110840126354204117383401 := by decide +kernel
  have hBridge19 : (q11EdgeS005G009082P01LogP4 * (q11EdgeS005G009082P01LogY ^ 2)) = q11EdgeS005G009082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082P01LogY ^ 2) 4 q11EdgeS005G009082P01LogP4 q11EdgeS005G009082P01LogP5 q11EdgeS005G009082P01LogP4_exact hBridge19
theorem q11EdgeS005G009082P01LogP6_exact : (q11EdgeS005G009082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G009082P01LogP6 := by
  have hBridge1 : q11EdgeS005G009082P01LogP6 = N3.frac (1144815353399483298556041240128157499340278249543462470921599921152757353519032403492325829015281846585214536831978707318641) (82611146533763863299676444263902142561587031714144226622184065985824157945808523397758360485148357671712164797000292167364037218293479281) := by simp only [q11EdgeS005G009082P01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G009082P01LogP5 = N3.frac (3539534944810048488047713596984211819957900397136839019421620638609379462976414946288606217771191843049) (1251792104664068120714954194161628697985637489254439450363060399807721921792967169538119681110840126354204117383401) := by simp only [q11EdgeS005G009082P01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G009082P01LogY = N3.frac (-17984344803) (256893562141) := by simp only [q11EdgeS005G009082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (256893562141 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (256893562141 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (65994302269491828503881 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-17984344803 : Int) * (-17984344803 : Int) * (65994302269491828503881 : Int) = (323436657993193108809 : Int) * 256893562141 * 256893562141 := by decide +kernel
  have hBridge8 : (q11EdgeS005G009082P01LogY * q11EdgeS005G009082P01LogY) = N3.frac (323436657993193108809) (65994302269491828503881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082P01LogY ^ 2) = (q11EdgeS005G009082P01LogY * q11EdgeS005G009082P01LogY) := pow_two q11EdgeS005G009082P01LogY
  have hBridge10 : (q11EdgeS005G009082P01LogY ^ 2) = N3.frac (323436657993193108809) (65994302269491828503881) := hBridge9.trans hBridge8
  have hInt11 : (1251792104664068120714954194161628697985637489254439450363060399807721921792967169538119681110840126354204117383401 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (65994302269491828503881 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (82611146533763863299676444263902142561587031714144226622184065985824157945808523397758360485148357671712164797000292167364037218293479281 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3539534944810048488047713596984211819957900397136839019421620638609379462976414946288606217771191843049 : Int) * (323436657993193108809 : Int) * (82611146533763863299676444263902142561587031714144226622184065985824157945808523397758360485148357671712164797000292167364037218293479281 : Int) = (1144815353399483298556041240128157499340278249543462470921599921152757353519032403492325829015281846585214536831978707318641 : Int) * 1251792104664068120714954194161628697985637489254439450363060399807721921792967169538119681110840126354204117383401 * 65994302269491828503881 := by decide +kernel
  have hBridge15 : (q11EdgeS005G009082P01LogP5 * (q11EdgeS005G009082P01LogY ^ 2)) = N3.frac (1144815353399483298556041240128157499340278249543462470921599921152757353519032403492325829015281846585214536831978707318641) (82611146533763863299676444263902142561587031714144226622184065985824157945808523397758360485148357671712164797000292167364037218293479281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (82611146533763863299676444263902142561587031714144226622184065985824157945808523397758360485148357671712164797000292167364037218293479281 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (82611146533763863299676444263902142561587031714144226622184065985824157945808523397758360485148357671712164797000292167364037218293479281 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1144815353399483298556041240128157499340278249543462470921599921152757353519032403492325829015281846585214536831978707318641 : Int) * 82611146533763863299676444263902142561587031714144226622184065985824157945808523397758360485148357671712164797000292167364037218293479281 = (1144815353399483298556041240128157499340278249543462470921599921152757353519032403492325829015281846585214536831978707318641 : Int) * 82611146533763863299676444263902142561587031714144226622184065985824157945808523397758360485148357671712164797000292167364037218293479281 := by decide +kernel
  have hBridge19 : (q11EdgeS005G009082P01LogP5 * (q11EdgeS005G009082P01LogY ^ 2)) = q11EdgeS005G009082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082P01LogY ^ 2) 5 q11EdgeS005G009082P01LogP5 q11EdgeS005G009082P01LogP6 q11EdgeS005G009082P01LogP5_exact hBridge19
def q11EdgeS005G009082P01LogPositive : QI := ⟨((303962074297 : Rat) / 549755813888), ((607924148597 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G009082P01LogPositive_exact : logPos q11EdgeS005G009082P01LogArgument q11EdgeS005G009082P01LogK = q11EdgeS005G009082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G009082P01LogArgument q11EdgeS005G009082P01LogK q11EdgeS005G009082P01LogDown q11EdgeS005G009082P01LogUp q11EdgeS005G009082P01LogY q11EdgeS005G009082P01LogH0 q11EdgeS005G009082P01LogP6 q11EdgeS005G009082P01LogPositive
    q11EdgeS005G009082P01LogDown_exact q11EdgeS005G009082P01LogUp_exact q11EdgeS005G009082P01LogY_exact q11EdgeS005G009082P01LogH0_exact q11EdgeS005G009082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G009082P01LogDown = N3.frac (119454608669) (137438953472) := by simp only [q11EdgeS005G009082P01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G009082P01LogUp = N3.frac (955636869353) (1099511627776) := by simp only [q11EdgeS005G009082P01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G009082P01LogY = N3.frac (-17984344803) (256893562141) := by simp only [q11EdgeS005G009082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G009082P01LogH0 = N3.frac (482729609429690121252957302786345767286288745148205298064716566820966091468765210820634571174353290383525969999537132) (481939960295666226475257364752227048724470433362959188389778253925972939890292360272176077227673448646368585192609385) := by simp only [q11EdgeS005G009082P01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G009082P01LogP6 = N3.frac (1144815353399483298556041240128157499340278249543462470921599921152757353519032403492325829015281846585214536831978707318641) (82611146533763863299676444263902142561587031714144226622184065985824157945808523397758360485148357671712164797000292167364037218293479281) := by simp only [q11EdgeS005G009082P01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (137438953472 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 137438953472 < (119454608669 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G009082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (256893562141 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-17984344803 : Int) * 1 < (0 : Int) * 256893562141 := by decide +kernel
  have hBridge16 : q11EdgeS005G009082P01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G009082P01LogY) = N3.frac (17984344803) (256893562141) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-17984344803) (256893562141))
  have hInt18 : (256893562141 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (481939960295666226475257364752227048724470433362959188389778253925972939890292360272176077227673448646368585192609385 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (123807273138445804484016507230944142409640780060444555870256425604142406647591278176237824768580944084691660474167851499437293285 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-17984344803 : Int) * (482729609429690121252957302786345767286288745148205298064716566820966091468765210820634571174353290383525969999537132 : Int) * (123807273138445804484016507230944142409640780060444555870256425604142406647591278176237824768580944084691660474167851499437293285 : Int) = (-8681575742601067326056062516746514919256214406963517417027251346174643758545510256049278715261614204794915155376709532289724996 : Int) * 256893562141 * 481939960295666226475257364752227048724470433362959188389778253925972939890292360272176077227673448646368585192609385 := by decide +kernel
  have hBridge22 : (q11EdgeS005G009082P01LogY * q11EdgeS005G009082P01LogH0) = N3.frac (-8681575742601067326056062516746514919256214406963517417027251346174643758545510256049278715261614204794915155376709532289724996) (123807273138445804484016507230944142409640780060444555870256425604142406647591278176237824768580944084691660474167851499437293285) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (123807273138445804484016507230944142409640780060444555870256425604142406647591278176237824768580944084691660474167851499437293285 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (123807273138445804484016507230944142409640780060444555870256425604142406647591278176237824768580944084691660474167851499437293285 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-8681575742601067326056062516746514919256214406963517417027251346174643758545510256049278715261614204794915155376709532289724996 : Int) * (123807273138445804484016507230944142409640780060444555870256425604142406647591278176237824768580944084691660474167851499437293285 : Int) = (-17363151485202134652112125033493029838512428813927034834054502692349287517091020512098557430523228409589830310753419064579449992 : Int) * 1 * 123807273138445804484016507230944142409640780060444555870256425604142406647591278176237824768580944084691660474167851499437293285 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G009082P01LogY * q11EdgeS005G009082P01LogH0)) = N3.frac (-17363151485202134652112125033493029838512428813927034834054502692349287517091020512098557430523228409589830310753419064579449992) (123807273138445804484016507230944142409640780060444555870256425604142406647591278176237824768580944084691660474167851499437293285) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (256893562141 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (82611146533763863299676444263902142561587031714144226622184065985824157945808523397758360485148357671712164797000292167364037218293479281 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (21222271705610723771195659939702668063288099051237247630402428884469362744350560815969489839393738529142083085143827206291888867306312701648669500621 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (17984344803 : Int) * (1144815353399483298556041240128157499340278249543462470921599921152757353519032403492325829015281846585214536831978707318641 : Int) * (21222271705610723771195659939702668063288099051237247630402428884469362744350560815969489839393738529142083085143827206291888867306312701648669500621 : Int) = (20588754051304605843271637681152504377225809065750906411544414162428801479880044167335809073433650685215046352114248349172659333372723 : Int) * 256893562141 * 82611146533763863299676444263902142561587031714144226622184065985824157945808523397758360485148357671712164797000292167364037218293479281 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G009082P01LogY) * q11EdgeS005G009082P01LogP6) = N3.frac (20588754051304605843271637681152504377225809065750906411544414162428801479880044167335809073433650685215046352114248349172659333372723) (21222271705610723771195659939702668063288099051237247630402428884469362744350560815969489839393738529142083085143827206291888867306312701648669500621) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (256893562141 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (256893562141 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (65994302269491828503881 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-17984344803 : Int) * (-17984344803 : Int) * (65994302269491828503881 : Int) = (323436657993193108809 : Int) * 256893562141 * 256893562141 := by decide +kernel
  have hBridge37 : (q11EdgeS005G009082P01LogY * q11EdgeS005G009082P01LogY) = N3.frac (323436657993193108809) (65994302269491828503881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G009082P01LogY ^ 2) = (q11EdgeS005G009082P01LogY * q11EdgeS005G009082P01LogY) := pow_two q11EdgeS005G009082P01LogY
  have hBridge39 : (q11EdgeS005G009082P01LogY ^ 2) = N3.frac (323436657993193108809) (65994302269491828503881) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (65994302269491828503881 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (65994302269491828503881 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 65994302269491828503881 - (323436657993193108809 : Int) * 1) * (65994302269491828503881 : Int) = (65670865611498635395072 : Int) * 1 * 65994302269491828503881 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G009082P01LogY ^ 2)) = N3.frac (65670865611498635395072) (65994302269491828503881) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (21222271705610723771195659939702668063288099051237247630402428884469362744350560815969489839393738529142083085143827206291888867306312701648669500621 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (65994302269491828503881 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (21118261807794751460339753716726989498762692870983528171166838724974473666013371405677667324735158840408838190644151897205173254347249518072354045952 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (65670865611498635395072 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (20588754051304605843271637681152504377225809065750906411544414162428801479880044167335809073433650685215046352114248349172659333372723 : Int) * 65994302269491828503881 * (21118261807794751460339753716726989498762692870983528171166838724974473666013371405677667324735158840408838190644151897205173254347249518072354045952 : Int) = (20588754051304605843271637681152504377225809065750906411544414162428801479880044167335809073433650685215046352114248349172659333372723 : Int) * 21222271705610723771195659939702668063288099051237247630402428884469362744350560815969489839393738529142083085143827206291888867306312701648669500621 * (65670865611498635395072 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G009082P01LogY) * q11EdgeS005G009082P01LogP6) / ((1 : Rat) - (q11EdgeS005G009082P01LogY ^ 2))) = N3.frac (20588754051304605843271637681152504377225809065750906411544414162428801479880044167335809073433650685215046352114248349172659333372723) (21118261807794751460339753716726989498762692870983528171166838724974473666013371405677667324735158840408838190644151897205173254347249518072354045952) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (21118261807794751460339753716726989498762692870983528171166838724974473666013371405677667324735158840408838190644151897205173254347249518072354045952 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (10559130903897375730169876858363494749381346435491764085583419362487236833006685702838833662367579420204419095322075948602586627173624759036177022976 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (20588754051304605843271637681152504377225809065750906411544414162428801479880044167335809073433650685215046352114248349172659333372723 : Int) * (10559130903897375730169876858363494749381346435491764085583419362487236833006685702838833662367579420204419095322075948602586627173624759036177022976 : Int) = (20588754051304605843271637681152504377225809065750906411544414162428801479880044167335809073433650685215046352114248349172659333372723 : Int) * 1 * 21118261807794751460339753716726989498762692870983528171166838724974473666013371405677667324735158840408838190644151897205173254347249518072354045952 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G009082P01LogY) * q11EdgeS005G009082P01LogP6) / ((1 : Rat) - (q11EdgeS005G009082P01LogY ^ 2)))) = N3.frac (20588754051304605843271637681152504377225809065750906411544414162428801479880044167335809073433650685215046352114248349172659333372723) (10559130903897375730169876858363494749381346435491764085583419362487236833006685702838833662367579420204419095322075948602586627173624759036177022976) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G009082P01LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G009082P01LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G009082P01LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G009082P01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((955636869353 : Int) * 137438953472 - (119454608669 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := by decide +kernel
  have hBridge71 : (q11EdgeS005G009082P01LogUp - q11EdgeS005G009082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (955636869352 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (119454608669 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 137438953472 * (955636869352 : Int) = (1 : Int) * 1099511627776 * (119454608669 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G009082P01LogUp - q11EdgeS005G009082P01LogDown) / q11EdgeS005G009082P01LogDown) = N3.frac (1) (955636869352) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (123807273138445804484016507230944142409640780060444555870256425604142406647591278176237824768580944084691660474167851499437293285 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (10559130903897375730169876858363494749381346435491764085583419362487236833006685702838833662367579420204419095322075948602586627173624759036177022976 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (369569581636408150555945690042722316228347125242211742995419677687053289155233999599359178182865279707154668336272658201090531951076866566266195804160 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-17363151485202134652112125033493029838512428813927034834054502692349287517091020512098557430523228409589830310753419064579449992 : Int) * 10559130903897375730169876858363494749381346435491764085583419362487236833006685702838833662367579420204419095322075948602586627173624759036177022976 - (20588754051304605843271637681152504377225809065750906411544414162428801479880044167335809073433650685215046352114248349172659333372723 : Int) * 123807273138445804484016507230944142409640780060444555870256425604142406647591278176237824768580944084691660474167851499437293285) * (369569581636408150555945690042722316228347125242211742995419677687053289155233999599359178182865279707154668336272658201090531951076866566266195804160 : Int) = (-51829690353491735234105447949940119378931567744848264678286561097586586387044064478859575963913598673326717503204476654769522285154419944908185647097 : Int) * 123807273138445804484016507230944142409640780060444555870256425604142406647591278176237824768580944084691660474167851499437293285 * 10559130903897375730169876858363494749381346435491764085583419362487236833006685702838833662367579420204419095322075948602586627173624759036177022976 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G009082P01LogY * q11EdgeS005G009082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G009082P01LogY) * q11EdgeS005G009082P01LogP6) / ((1 : Rat) - (q11EdgeS005G009082P01LogY ^ 2))))) = N3.frac (-51829690353491735234105447949940119378931567744848264678286561097586586387044064478859575963913598673326717503204476654769522285154419944908185647097) (369569581636408150555945690042722316228347125242211742995419677687053289155233999599359178182865279707154668336272658201090531951076866566266195804160) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G009082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (369569581636408150555945690042722316228347125242211742995419677687053289155233999599359178182865279707154668336272658201090531951076866566266195804160 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (35244901813164534621805733684799415228686058544369863795797317284303025165103340110717695062910583468165842851283326931103757090671240479113216000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-51829690353491735234105447949940119378931567744848264678286561097586586387044064478859575963913598673326717503204476654769522285154419944908185647097 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 369569581636408150555945690042722316228347125242211742995419677687053289155233999599359178182865279707154668336272658201090531951076866566266195804160) * (35244901813164534621805733684799415228686058544369863795797317284303025165103340110717695062910583468165842851283326931103757090671240479113216000000000000000000000 : Int) = (19487039869165717448546747435748735772880096577395474759302715960379073842704623172240490021835195859729967263333051681389852434379685268298184572189625130915439447 : Int) * 369569581636408150555945690042722316228347125242211742995419677687053289155233999599359178182865279707154668336272658201090531951076866566266195804160 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G009082P01LogY * q11EdgeS005G009082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G009082P01LogY) * q11EdgeS005G009082P01LogP6) / ((1 : Rat) - (q11EdgeS005G009082P01LogY ^ 2))))) + ((q11EdgeS005G009082P01LogK : Rat) * L2.lo)) = N3.frac (19487039869165717448546747435748735772880096577395474759302715960379073842704623172240490021835195859729967263333051681389852434379685268298184572189625130915439447) (35244901813164534621805733684799415228686058544369863795797317284303025165103340110717695062910583468165842851283326931103757090671240479113216000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (123807273138445804484016507230944142409640780060444555870256425604142406647591278176237824768580944084691660474167851499437293285 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (10559130903897375730169876858363494749381346435491764085583419362487236833006685702838833662367579420204419095322075948602586627173624759036177022976 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (369569581636408150555945690042722316228347125242211742995419677687053289155233999599359178182865279707154668336272658201090531951076866566266195804160 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-17363151485202134652112125033493029838512428813927034834054502692349287517091020512098557430523228409589830310753419064579449992 : Int) * 10559130903897375730169876858363494749381346435491764085583419362487236833006685702838833662367579420204419095322075948602586627173624759036177022976 + (20588754051304605843271637681152504377225809065750906411544414162428801479880044167335809073433650685215046352114248349172659333372723 : Int) * 123807273138445804484016507230944142409640780060444555870256425604142406647591278176237824768580944084691660474167851499437293285) * (369569581636408150555945690042722316228347125242211742995419677687053289155233999599359178182865279707154668336272658201090531951076866566266195804160 : Int) = (-51829690353490294021321856627531090364293887069541858871651958534137778278052694462755984360821885166691577147656511601524874287769977858754849556487 : Int) * 123807273138445804484016507230944142409640780060444555870256425604142406647591278176237824768580944084691660474167851499437293285 * 10559130903897375730169876858363494749381346435491764085583419362487236833006685702838833662367579420204419095322075948602586627173624759036177022976 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G009082P01LogY * q11EdgeS005G009082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G009082P01LogY) * q11EdgeS005G009082P01LogP6) / ((1 : Rat) - (q11EdgeS005G009082P01LogY ^ 2))))) = N3.frac (-51829690353490294021321856627531090364293887069541858871651958534137778278052694462755984360821885166691577147656511601524874287769977858754849556487) (369569581636408150555945690042722316228347125242211742995419677687053289155233999599359178182865279707154668336272658201090531951076866566266195804160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (369569581636408150555945690042722316228347125242211742995419677687053289155233999599359178182865279707154668336272658201090531951076866566266195804160 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (955636869352 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (369569581636408150555945690042722316228347125242211742995419677687053289155233999599359178182865279707154668336272658201090531951076866566266195804160 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-51829690353490294021321856627531090364293887069541858871651958534137778278052694462755984360821885166691577147656511601524874287769977858754849556487 : Int) * 955636869352 + (1 : Int) * 369569581636408150555945690042722316228347125242211742995419677687053289155233999599359178182865279707154668336272658201090531951076866566266195804160) * (369569581636408150555945690042722316228347125242211742995419677687053289155233999599359178182865279707154668336272658201090531951076866566266195804160 : Int) = (-51829690353103568065586173710783991416453121534376641573130112519094871974704586332808247970318772452728497930803744084448156633221128595437151078407 : Int) * 369569581636408150555945690042722316228347125242211742995419677687053289155233999599359178182865279707154668336272658201090531951076866566266195804160 * 955636869352 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G009082P01LogY * q11EdgeS005G009082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G009082P01LogY) * q11EdgeS005G009082P01LogP6) / ((1 : Rat) - (q11EdgeS005G009082P01LogY ^ 2))))) + ((q11EdgeS005G009082P01LogUp - q11EdgeS005G009082P01LogDown) / q11EdgeS005G009082P01LogDown)) = N3.frac (-51829690353103568065586173710783991416453121534376641573130112519094871974704586332808247970318772452728497930803744084448156633221128595437151078407) (369569581636408150555945690042722316228347125242211742995419677687053289155233999599359178182865279707154668336272658201090531951076866566266195804160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G009082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (369569581636408150555945690042722316228347125242211742995419677687053289155233999599359178182865279707154668336272658201090531951076866566266195804160 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (35244901813164534621805733684799415228686058544369863795797317284303025165103340110717695062910583468165842851283326931103757090671240479113216000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-51829690353103568065586173710783991416453121534376641573130112519094871974704586332808247970318772452728497930803744084448156633221128595437151078407 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 369569581636408150555945690042722316228347125242211742995419677687053289155233999599359178182865279707154668336272658201090531951076866566266195804160) * (35244901813164534621805733684799415228686058544369863795797317284303025165103340110717695062910583468165842851283326931103757090671240479113216000000000000000000000 : Int) = (19487039869202735954490889188067359898650130595007392772053798924678650235387165765599329179201954227287261989760473046176813066729611645372628875763336227351583913 : Int) * 369569581636408150555945690042722316228347125242211742995419677687053289155233999599359178182865279707154668336272658201090531951076866566266195804160 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G009082P01LogY * q11EdgeS005G009082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G009082P01LogY) * q11EdgeS005G009082P01LogP6) / ((1 : Rat) - (q11EdgeS005G009082P01LogY ^ 2))))) + ((q11EdgeS005G009082P01LogUp - q11EdgeS005G009082P01LogDown) / q11EdgeS005G009082P01LogDown)) + ((q11EdgeS005G009082P01LogK : Rat) * L2.hi)) = N3.frac (19487039869202735954490889188067359898650130595007392772053798924678650235387165765599329179201954227287261989760473046176813066729611645372628875763336227351583913) (35244901813164534621805733684799415228686058544369863795797317284303025165103340110717695062910583468165842851283326931103757090671240479113216000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (35244901813164534621805733684799415228686058544369863795797317284303025165103340110717695062910583468165842851283326931103757090671240479113216000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (607924148594 : Int) * 35244901813164534621805733684799415228686058544369863795797317284303025165103340110717695062910583468165842851283326931103757090671240479113216000000000000000000000 ≤ (19487039869165717448546747435748735772880096577395474759302715960379073842704623172240490021835195859729967263333051681389852434379685268298184572189625130915439447 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (19487039869165717448546747435748735772880096577395474759302715960379073842704623172240490021835195859729967263333051681389852434379685268298184572189625130915439447 : Int) * 1099511627776 < ((607924148594 : Int)+1) * 35244901813164534621805733684799415228686058544369863795797317284303025165103340110717695062910583468165842851283326931103757090671240479113216000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G009082P01LogY * q11EdgeS005G009082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G009082P01LogY) * q11EdgeS005G009082P01LogP6) / ((1 : Rat) - (q11EdgeS005G009082P01LogY ^ 2))))) + ((q11EdgeS005G009082P01LogK : Rat) * L2.lo))) = N3.frac (607924148594) 1099511627776 := root129_rdn_cert (607924148594 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (35244901813164534621805733684799415228686058544369863795797317284303025165103340110717695062910583468165842851283326931103757090671240479113216000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((607924148597 : Int)-1) * 35244901813164534621805733684799415228686058544369863795797317284303025165103340110717695062910583468165842851283326931103757090671240479113216000000000000000000000 < (19487039869202735954490889188067359898650130595007392772053798924678650235387165765599329179201954227287261989760473046176813066729611645372628875763336227351583913 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (19487039869202735954490889188067359898650130595007392772053798924678650235387165765599329179201954227287261989760473046176813066729611645372628875763336227351583913 : Int) * 1099511627776 ≤ (607924148597 : Int) * 35244901813164534621805733684799415228686058544369863795797317284303025165103340110717695062910583468165842851283326931103757090671240479113216000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G009082P01LogY * q11EdgeS005G009082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G009082P01LogY) * q11EdgeS005G009082P01LogP6) / ((1 : Rat) - (q11EdgeS005G009082P01LogY ^ 2))))) + ((q11EdgeS005G009082P01LogUp - q11EdgeS005G009082P01LogDown) / q11EdgeS005G009082P01LogDown)) + ((q11EdgeS005G009082P01LogK : Rat) * L2.hi))) = N3.frac (607924148597) 1099511627776 := root129_rup_cert (607924148597 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G009082P01LogPositive.lo = N3.frac (303962074297) (549755813888) := by simp only [q11EdgeS005G009082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G009082P01LogPositive.hi = N3.frac (607924148597) (1099511627776) := by simp only [q11EdgeS005G009082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (607924148594 : Int) * 549755813888 = (303962074297 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G009082P01LogY * q11EdgeS005G009082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G009082P01LogY) * q11EdgeS005G009082P01LogP6) / ((1 : Rat) - (q11EdgeS005G009082P01LogY ^ 2))))) + ((q11EdgeS005G009082P01LogK : Rat) * L2.lo))) = q11EdgeS005G009082P01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (607924148597 : Int) * 1099511627776 = (607924148597 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G009082P01LogY * q11EdgeS005G009082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G009082P01LogY) * q11EdgeS005G009082P01LogP6) / ((1 : Rat) - (q11EdgeS005G009082P01LogY ^ 2))))) + ((q11EdgeS005G009082P01LogUp - q11EdgeS005G009082P01LogDown) / q11EdgeS005G009082P01LogDown)) + ((q11EdgeS005G009082P01LogK : Rat) * L2.hi))) = q11EdgeS005G009082P01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G009082P01LogValue : QI := ⟨((303962074297 : Rat) / 549755813888), ((607924148597 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G009082P01LogValue_exact : logI q11EdgeS005G009082P01LogArgument = q11EdgeS005G009082P01LogValue := by
  refine q11LogI082_exact q11EdgeS005G009082P01LogArgument q11EdgeS005G009082P01LogK q11EdgeS005G009082P01LogPositive q11EdgeS005G009082P01LogValue q11EdgeS005G009082P01LogK_exact q11EdgeS005G009082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G009082P01LogArgument = N3.frac (12361546565565659896285172006089786998049) (7111312163654787188196850393227006250000) := by simp only [q11EdgeS005G009082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (7111312163654787188196850393227006250000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 7111312163654787188196850393227006250000 < (12361546565565659896285172006089786998049 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G009082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G009082P01LogPositive.lo = N3.frac (303962074297) (549755813888) := by simp only [q11EdgeS005G009082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G009082P01LogPositive.hi = N3.frac (607924148597) (1099511627776) := by simp only [q11EdgeS005G009082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G009082P01LogValue.lo = N3.frac (303962074297) (549755813888) := by simp only [q11EdgeS005G009082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G009082P01LogValue.hi = N3.frac (607924148597) (1099511627776) := by simp only [q11EdgeS005G009082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (303962074297 : Int) * 549755813888 = (303962074297 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G009082P01LogPositive.lo = q11EdgeS005G009082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (607924148597 : Int) * 1099511627776 = (607924148597 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G009082P01LogPositive.hi = q11EdgeS005G009082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G009082P01AtanMagnitude : Rat := ((7939686956135980249 : Rat) / 13756374215625000000)
def q11EdgeS005G009082P01AtanReduced : Rat := ((7939686956135980249 : Rat) / 13756374215625000000)
def q11EdgeS005G009082P01AtanRatio : Rat := ((2122999696646960498 : Rat) / 35452435387385980249)
def q11EdgeS005G009082P01AtanDown : Rat := ((65842101585 : Rat) / 1099511627776)
def q11EdgeS005G009082P01AtanUp : Rat := ((32921050793 : Rat) / 549755813888)
def q11EdgeS005G009082P01AtanIndex : Nat := 2
theorem q11EdgeS005G009082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G009082P01AtanArgument = q11EdgeS005G009082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS005G009082P01AtanArgument = N3.frac (7939686956135980249) (13756374215625000000) := by simp only [q11EdgeS005G009082P01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (13756374215625000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 13756374215625000000 ≤ (7939686956135980249 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G009082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G009082P01AtanMagnitude = N3.frac (7939686956135980249) (13756374215625000000) := by simp only [q11EdgeS005G009082P01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (13756374215625000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (13756374215625000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (7939686956135980249 : Int) * 13756374215625000000 = (7939686956135980249 : Int) * 13756374215625000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G009082P01AtanArgument = q11EdgeS005G009082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G009082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS005G009082P01AtanMagnitude = q11EdgeS005G009082P01AtanReduced := by
  have hBridge1 : q11EdgeS005G009082P01AtanMagnitude = N3.frac (7939686956135980249) (13756374215625000000) := by simp only [q11EdgeS005G009082P01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (13756374215625000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (7939686956135980249 : Int) * 1 ≤ (1 : Int) * 13756374215625000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G009082P01AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G009082P01AtanReduced = N3.frac (7939686956135980249) (13756374215625000000) := by simp only [q11EdgeS005G009082P01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (13756374215625000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (13756374215625000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (7939686956135980249 : Int) * 13756374215625000000 = (7939686956135980249 : Int) * 13756374215625000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G009082P01AtanMagnitude = q11EdgeS005G009082P01AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G009082P01AtanIndex_exact : atIdx q11EdgeS005G009082P01AtanReduced = q11EdgeS005G009082P01AtanIndex := by
  have hBridge1 : q11EdgeS005G009082P01AtanReduced = N3.frac (7939686956135980249) (13756374215625000000) := by simp only [q11EdgeS005G009082P01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (13756374215625000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 13756374215625000000 ≤ (7939686956135980249 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G009082P01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (13756374215625000000 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 13756374215625000000 ≤ (7939686956135980249 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G009082P01AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (13756374215625000000 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (7939686956135980249 : Int) * 8 < (5 : Int) * 13756374215625000000 := by decide +kernel
  have hBridge37 : q11EdgeS005G009082P01AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G009082P01AtanIndex]
theorem q11EdgeS005G009082P01AtanRatio_exact : (q11EdgeS005G009082P01AtanReduced - (q11EdgeS005G009082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS005G009082P01AtanReduced * ((q11EdgeS005G009082P01AtanIndex : Rat) / 4)) = q11EdgeS005G009082P01AtanRatio := by
  have hBridge1 : q11EdgeS005G009082P01AtanReduced = N3.frac (7939686956135980249) (13756374215625000000) := by simp only [q11EdgeS005G009082P01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G009082P01AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G009082P01AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G009082P01AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G009082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (13756374215625000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (13756374215625000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((7939686956135980249 : Int) * 2 - (1 : Int) * 13756374215625000000) * (13756374215625000000 : Int) = (1061499848323480249 : Int) * 13756374215625000000 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G009082P01AtanReduced - ((q11EdgeS005G009082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (1061499848323480249) (13756374215625000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (13756374215625000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (27512748431250000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (7939686956135980249 : Int) * (1 : Int) * (27512748431250000000 : Int) = (7939686956135980249 : Int) * 13756374215625000000 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G009082P01AtanReduced * ((q11EdgeS005G009082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (7939686956135980249) (27512748431250000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (27512748431250000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (27512748431250000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 27512748431250000000 + (7939686956135980249 : Int) * 1) * (27512748431250000000 : Int) = (35452435387385980249 : Int) * 1 * 27512748431250000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G009082P01AtanReduced * ((q11EdgeS005G009082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (35452435387385980249) (27512748431250000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (13756374215625000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (27512748431250000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (35452435387385980249 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (35452435387385980249 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1061499848323480249 : Int) * 27512748431250000000 * (35452435387385980249 : Int) = (2122999696646960498 : Int) * 13756374215625000000 * (35452435387385980249 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G009082P01AtanReduced - ((q11EdgeS005G009082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G009082P01AtanReduced * ((q11EdgeS005G009082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (2122999696646960498) (35452435387385980249) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G009082P01AtanRatio = N3.frac (2122999696646960498) (35452435387385980249) := by simp only [q11EdgeS005G009082P01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (35452435387385980249 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (35452435387385980249 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (2122999696646960498 : Int) * 35452435387385980249 = (2122999696646960498 : Int) * 35452435387385980249 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G009082P01AtanReduced - ((q11EdgeS005G009082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G009082P01AtanReduced * ((q11EdgeS005G009082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G009082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G009082P01AtanDown_exact : rdn q11EdgeS005G009082P01AtanRatio = q11EdgeS005G009082P01AtanDown := by
  have hBridge1 : q11EdgeS005G009082P01AtanRatio = N3.frac (2122999696646960498) (35452435387385980249) := by simp only [q11EdgeS005G009082P01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (35452435387385980249 : Nat) := by decide +kernel
  have hInt3 : (65842101585 : Int) * 35452435387385980249 ≤ (2122999696646960498 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (2122999696646960498 : Int) * 1099511627776 < ((65842101585 : Int)+1) * 35452435387385980249 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G009082P01AtanRatio) = N3.frac (65842101585) 1099511627776 := root129_rdn_cert (65842101585 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G009082P01AtanDown = N3.frac (65842101585) (1099511627776) := by simp only [q11EdgeS005G009082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (65842101585 : Int) * 1099511627776 = (65842101585 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G009082P01AtanRatio) = q11EdgeS005G009082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G009082P01AtanUp_exact : rup q11EdgeS005G009082P01AtanRatio = q11EdgeS005G009082P01AtanUp := by
  have hBridge1 : q11EdgeS005G009082P01AtanRatio = N3.frac (2122999696646960498) (35452435387385980249) := by simp only [q11EdgeS005G009082P01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (35452435387385980249 : Nat) := by decide +kernel
  have hInt3 : ((65842101586 : Int)-1) * 35452435387385980249 < (2122999696646960498 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (2122999696646960498 : Int) * 1099511627776 ≤ (65842101586 : Int) * 35452435387385980249 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G009082P01AtanRatio) = N3.frac (65842101586) 1099511627776 := root129_rup_cert (65842101586 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G009082P01AtanUp = N3.frac (32921050793) (549755813888) := by simp only [q11EdgeS005G009082P01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (65842101586 : Int) * 549755813888 = (32921050793 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G009082P01AtanRatio) = q11EdgeS005G009082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G009082P01AtanH0 : Rat := ((198596080081370856976631000898085173876789500393620884491371072473763194924085158437516552181995715430218958041284833745177 : Rat) / (77 * 2 ^ 400))
def q11EdgeS005G009082P01AtanH1 : Rat := ((164118031948328292994624119600548635082851264674812104421715347478634435379672130216651347322513557 : Rat) / (231 * 2 ^ 320))
def q11EdgeS005G009082P01AtanH2 : Rat := ((135699719876074442173048892011979854111983006663663837134994232023992962877 : Rat) / (385 * 2 ^ 240))
def q11EdgeS005G009082P01AtanH3 : Rat := ((16031810637548168262337585701055491465775903002311 : Rat) / (77 * 2 ^ 160))
def q11EdgeS005G009082P01AtanH4 : Rat := ((13259167374690755786157911 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G009082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G009082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G009082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G009082P01AtanP1 : Rat := ((4335182341129459512225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G009082P01AtanP2 : Rat := ((18793805930840701463561347002755534924450625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G009082P01AtanP3 : Rat := ((81474575593994713217541955792168568938827815908651455138596390625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G009082P01AtanP4 : Rat := ((353207141366103125203184623389183588069174113176581592351592892703617111626458062890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G009082P01AtanP5 : Rat := ((1531217362011146908601400347017376646765085935549862544158723369908579655739633815384829551679363686025390625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G009082P01AtanP6 : Rat := ((6638106468221558976121946116061357205078610637432542375790723246464271158401392775337378607075160080199117767518178244277587890625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G009082P01AtanH6_exact : hsum (-q11EdgeS005G009082P01AtanDown ^ 2) 6 0 = q11EdgeS005G009082P01AtanH6 := by
  have hBridge1 : q11EdgeS005G009082P01AtanDown = N3.frac (65842101585) (1099511627776) := by simp only [q11EdgeS005G009082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (65842101585 : Int) * (65842101585 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4335182341129459512225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G009082P01AtanDown * q11EdgeS005G009082P01AtanDown) = N3.frac (4335182341129459512225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082P01AtanDown ^ 2) = (q11EdgeS005G009082P01AtanDown * q11EdgeS005G009082P01AtanDown) := pow_two q11EdgeS005G009082P01AtanDown
  have hBridge8 : (q11EdgeS005G009082P01AtanDown ^ 2) = N3.frac (4335182341129459512225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G009082P01AtanDown ^ 2)) = N3.frac (-4335182341129459512225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4335182341129459512225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G009082P01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G009082P01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G009082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G009082P01AtanH5_exact : hsum (-q11EdgeS005G009082P01AtanDown ^ 2) 5 1 = q11EdgeS005G009082P01AtanH5 := by
  have hBridge1 : q11EdgeS005G009082P01AtanDown = N3.frac (65842101585) (1099511627776) := by simp only [q11EdgeS005G009082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (65842101585 : Int) * (65842101585 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4335182341129459512225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G009082P01AtanDown * q11EdgeS005G009082P01AtanDown) = N3.frac (4335182341129459512225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082P01AtanDown ^ 2) = (q11EdgeS005G009082P01AtanDown * q11EdgeS005G009082P01AtanDown) := pow_two q11EdgeS005G009082P01AtanDown
  have hBridge8 : (q11EdgeS005G009082P01AtanDown ^ 2) = N3.frac (4335182341129459512225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G009082P01AtanDown ^ 2)) = N3.frac (-4335182341129459512225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4335182341129459512225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G009082P01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G009082P01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G009082P01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G009082P01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-4335182341129459512225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G009082P01AtanDown ^ 2)) * q11EdgeS005G009082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G009082P01AtanDown ^ 2)) * q11EdgeS005G009082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G009082P01AtanDown ^ 2)) * q11EdgeS005G009082P01AtanH6)) = q11EdgeS005G009082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G009082P01AtanDown ^ 2) 5 0 q11EdgeS005G009082P01AtanH6 q11EdgeS005G009082P01AtanH5 q11EdgeS005G009082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b23bc16de7516bae : q11EdgeS005G009082P01AtanH4 = N3.frac (13259167374690755786157911) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G009082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082P01AtanH4_exact : hsum (-q11EdgeS005G009082P01AtanDown ^ 2) 4 2 = q11EdgeS005G009082P01AtanH4 := by
  have hBridge1 : q11EdgeS005G009082P01AtanDown = N3.frac (65842101585) (1099511627776) := by simp only [q11EdgeS005G009082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (65842101585 : Int) * (65842101585 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4335182341129459512225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G009082P01AtanDown * q11EdgeS005G009082P01AtanDown) = N3.frac (4335182341129459512225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082P01AtanDown ^ 2) = (q11EdgeS005G009082P01AtanDown * q11EdgeS005G009082P01AtanDown) := pow_two q11EdgeS005G009082P01AtanDown
  have hBridge8 : (q11EdgeS005G009082P01AtanDown ^ 2) = N3.frac (4335182341129459512225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G009082P01AtanDown ^ 2)) = N3.frac (-4335182341129459512225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4335182341129459512225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G009082P01AtanH4 = N3.frac (13259167374690755786157911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b23bc16de7516bae
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G009082P01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G009082P01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4335182341129459512225 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-4335182341129459512225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G009082P01AtanDown ^ 2)) * q11EdgeS005G009082P01AtanH5) = N3.frac (-4335182341129459512225) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-4335182341129459512225 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13259167374690755786157911 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G009082P01AtanDown ^ 2)) * q11EdgeS005G009082P01AtanH5)) = N3.frac (13259167374690755786157911) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13259167374690755786157911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13259167374690755786157911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G009082P01AtanDown ^ 2)) * q11EdgeS005G009082P01AtanH5)) = q11EdgeS005G009082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G009082P01AtanDown ^ 2) 4 1 q11EdgeS005G009082P01AtanH5 q11EdgeS005G009082P01AtanH4 q11EdgeS005G009082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_ffca5787c17893d0 : q11EdgeS005G009082P01AtanH3 = N3.frac (16031810637548168262337585701055491465775903002311) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G009082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082P01AtanH3_exact : hsum (-q11EdgeS005G009082P01AtanDown ^ 2) 3 3 = q11EdgeS005G009082P01AtanH3 := by
  have hBridge1 : q11EdgeS005G009082P01AtanDown = N3.frac (65842101585) (1099511627776) := by simp only [q11EdgeS005G009082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (65842101585 : Int) * (65842101585 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4335182341129459512225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G009082P01AtanDown * q11EdgeS005G009082P01AtanDown) = N3.frac (4335182341129459512225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082P01AtanDown ^ 2) = (q11EdgeS005G009082P01AtanDown * q11EdgeS005G009082P01AtanDown) := pow_two q11EdgeS005G009082P01AtanDown
  have hBridge8 : (q11EdgeS005G009082P01AtanDown ^ 2) = N3.frac (4335182341129459512225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G009082P01AtanDown ^ 2)) = N3.frac (-4335182341129459512225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4335182341129459512225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G009082P01AtanH3 = N3.frac (16031810637548168262337585701055491465775903002311) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ffca5787c17893d0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G009082P01AtanH4 = N3.frac (13259167374690755786157911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b23bc16de7516bae
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4335182341129459512225 : Int) * (13259167374690755786157911 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-6386767584537691128992494117660250062764995775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G009082P01AtanDown ^ 2)) * q11EdgeS005G009082P01AtanH4) = N3.frac (-6386767584537691128992494117660250062764995775) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-6386767584537691128992494117660250062764995775 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16031810637548168262337585701055491465775903002311 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G009082P01AtanDown ^ 2)) * q11EdgeS005G009082P01AtanH4)) = N3.frac (16031810637548168262337585701055491465775903002311) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16031810637548168262337585701055491465775903002311 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16031810637548168262337585701055491465775903002311 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G009082P01AtanDown ^ 2)) * q11EdgeS005G009082P01AtanH4)) = q11EdgeS005G009082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G009082P01AtanDown ^ 2) 3 2 q11EdgeS005G009082P01AtanH4 q11EdgeS005G009082P01AtanH3 q11EdgeS005G009082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_9b3279155bc924e5 : q11EdgeS005G009082P01AtanH2 = N3.frac (135699719876074442173048892011979854111983006663663837134994232023992962877) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G009082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082P01AtanH2_exact : hsum (-q11EdgeS005G009082P01AtanDown ^ 2) 2 4 = q11EdgeS005G009082P01AtanH2 := by
  have hBridge1 : q11EdgeS005G009082P01AtanDown = N3.frac (65842101585) (1099511627776) := by simp only [q11EdgeS005G009082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (65842101585 : Int) * (65842101585 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4335182341129459512225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G009082P01AtanDown * q11EdgeS005G009082P01AtanDown) = N3.frac (4335182341129459512225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082P01AtanDown ^ 2) = (q11EdgeS005G009082P01AtanDown * q11EdgeS005G009082P01AtanDown) := pow_two q11EdgeS005G009082P01AtanDown
  have hBridge8 : (q11EdgeS005G009082P01AtanDown ^ 2) = N3.frac (4335182341129459512225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G009082P01AtanDown ^ 2)) = N3.frac (-4335182341129459512225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4335182341129459512225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G009082P01AtanH2 = N3.frac (135699719876074442173048892011979854111983006663663837134994232023992962877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9b3279155bc924e5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G009082P01AtanH3 = N3.frac (16031810637548168262337585701055491465775903002311) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ffca5787c17893d0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-4335182341129459512225 : Int) * (16031810637548168262337585701055491465775903002311 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-69500822372230240973003109044974321346650679151764528073889095107751975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G009082P01AtanDown ^ 2)) * q11EdgeS005G009082P01AtanH3) = N3.frac (-69500822372230240973003109044974321346650679151764528073889095107751975) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-69500822372230240973003109044974321346650679151764528073889095107751975 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135699719876074442173048892011979854111983006663663837134994232023992962877 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G009082P01AtanDown ^ 2)) * q11EdgeS005G009082P01AtanH3)) = N3.frac (135699719876074442173048892011979854111983006663663837134994232023992962877) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135699719876074442173048892011979854111983006663663837134994232023992962877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135699719876074442173048892011979854111983006663663837134994232023992962877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G009082P01AtanDown ^ 2)) * q11EdgeS005G009082P01AtanH3)) = q11EdgeS005G009082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G009082P01AtanDown ^ 2) 2 3 q11EdgeS005G009082P01AtanH3 q11EdgeS005G009082P01AtanH2 q11EdgeS005G009082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ebfc4bd593ed334d : q11EdgeS005G009082P01AtanH1 = N3.frac (164118031948328292994624119600548635082851264674812104421715347478634435379672130216651347322513557) (((231 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G009082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082P01AtanH1_exact : hsum (-q11EdgeS005G009082P01AtanDown ^ 2) 1 5 = q11EdgeS005G009082P01AtanH1 := by
  have hBridge1 : q11EdgeS005G009082P01AtanDown = N3.frac (65842101585) (1099511627776) := by simp only [q11EdgeS005G009082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (65842101585 : Int) * (65842101585 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4335182341129459512225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G009082P01AtanDown * q11EdgeS005G009082P01AtanDown) = N3.frac (4335182341129459512225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082P01AtanDown ^ 2) = (q11EdgeS005G009082P01AtanDown * q11EdgeS005G009082P01AtanDown) := pow_two q11EdgeS005G009082P01AtanDown
  have hBridge8 : (q11EdgeS005G009082P01AtanDown ^ 2) = N3.frac (4335182341129459512225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G009082P01AtanDown ^ 2)) = N3.frac (-4335182341129459512225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4335182341129459512225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G009082P01AtanH1 = N3.frac (164118031948328292994624119600548635082851264674812104421715347478634435379672130216651347322513557) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ebfc4bd593ed334d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G009082P01AtanH2 = N3.frac (135699719876074442173048892011979854111983006663663837134994232023992962877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9b3279155bc924e5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-4335182341129459512225 : Int) * (135699719876074442173048892011979854111983006663663837134994232023992962877 : Int) * (((77 * 2 ^ 320 : Nat) : Int) : Int) = (-117656605860594449930850591502292580518994515550052954735618774558827835145730711705577790534265 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G009082P01AtanDown ^ 2)) * q11EdgeS005G009082P01AtanH2) = N3.frac (-117656605860594449930850591502292580518994515550052954735618774558827835145730711705577790534265) (((77 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 320 : Nat) : Int) + (-117656605860594449930850591502292580518994515550052954735618774558827835145730711705577790534265 : Int) * 3) * (((231 * 2 ^ 320 : Nat) : Int) : Int) = (164118031948328292994624119600548635082851264674812104421715347478634435379672130216651347322513557 : Int) * 3 * ((77 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G009082P01AtanDown ^ 2)) * q11EdgeS005G009082P01AtanH2)) = N3.frac (164118031948328292994624119600548635082851264674812104421715347478634435379672130216651347322513557) (((231 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (164118031948328292994624119600548635082851264674812104421715347478634435379672130216651347322513557 : Int) * ((231 * 2 ^ 320 : Nat) : Int) = (164118031948328292994624119600548635082851264674812104421715347478634435379672130216651347322513557 : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G009082P01AtanDown ^ 2)) * q11EdgeS005G009082P01AtanH2)) = q11EdgeS005G009082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G009082P01AtanDown ^ 2) 1 4 q11EdgeS005G009082P01AtanH2 q11EdgeS005G009082P01AtanH1 q11EdgeS005G009082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_f157ca35bbfae1fe : q11EdgeS005G009082P01AtanH0 = N3.frac (198596080081370856976631000898085173876789500393620884491371072473763194924085158437516552181995715430218958041284833745177) (((77 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G009082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082P01AtanH0_exact : hsum (-q11EdgeS005G009082P01AtanDown ^ 2) 0 6 = q11EdgeS005G009082P01AtanH0 := by
  have hBridge1 : q11EdgeS005G009082P01AtanDown = N3.frac (65842101585) (1099511627776) := by simp only [q11EdgeS005G009082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (65842101585 : Int) * (65842101585 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4335182341129459512225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G009082P01AtanDown * q11EdgeS005G009082P01AtanDown) = N3.frac (4335182341129459512225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082P01AtanDown ^ 2) = (q11EdgeS005G009082P01AtanDown * q11EdgeS005G009082P01AtanDown) := pow_two q11EdgeS005G009082P01AtanDown
  have hBridge8 : (q11EdgeS005G009082P01AtanDown ^ 2) = N3.frac (4335182341129459512225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G009082P01AtanDown ^ 2)) = N3.frac (-4335182341129459512225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4335182341129459512225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G009082P01AtanH0 = N3.frac (198596080081370856976631000898085173876789500393620884491371072473763194924085158437516552181995715430218958041284833745177) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f157ca35bbfae1fe
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G009082P01AtanH1 = N3.frac (164118031948328292994624119600548635082851264674812104421715347478634435379672130216651347322513557) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ebfc4bd593ed334d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-4335182341129459512225 : Int) * (164118031948328292994624119600548635082851264674812104421715347478634435379672130216651347322513557 : Int) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (-237160531321104426874775346146740446597845654229325996589697979866671971211613548966140020574897590345586200616723244775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G009082P01AtanDown ^ 2)) * q11EdgeS005G009082P01AtanH1) = N3.frac (-237160531321104426874775346146740446597845654229325996589697979866671971211613548966140020574897590345586200616723244775) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 400 : Nat) : Int) + (-237160531321104426874775346146740446597845654229325996589697979866671971211613548966140020574897590345586200616723244775 : Int) * 1) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (198596080081370856976631000898085173876789500393620884491371072473763194924085158437516552181995715430218958041284833745177 : Int) * 1 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G009082P01AtanDown ^ 2)) * q11EdgeS005G009082P01AtanH1)) = N3.frac (198596080081370856976631000898085173876789500393620884491371072473763194924085158437516552181995715430218958041284833745177) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (198596080081370856976631000898085173876789500393620884491371072473763194924085158437516552181995715430218958041284833745177 : Int) * ((77 * 2 ^ 400 : Nat) : Int) = (198596080081370856976631000898085173876789500393620884491371072473763194924085158437516552181995715430218958041284833745177 : Int) * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G009082P01AtanDown ^ 2)) * q11EdgeS005G009082P01AtanH1)) = q11EdgeS005G009082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G009082P01AtanDown ^ 2) 0 5 q11EdgeS005G009082P01AtanH1 q11EdgeS005G009082P01AtanH0 q11EdgeS005G009082P01AtanH1_exact hBridge33
theorem q11EdgeS005G009082P01AtanP0_exact : (q11EdgeS005G009082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G009082P01AtanP0 := by
  have hBridge1 : q11EdgeS005G009082P01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G009082P01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G009082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ca4bec9ab232a49b : q11EdgeS005G009082P01AtanP1 = N3.frac (4335182341129459512225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G009082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082P01AtanP1_exact : (q11EdgeS005G009082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G009082P01AtanP1 := by
  have hBridge1 : q11EdgeS005G009082P01AtanP1 = N3.frac (4335182341129459512225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ca4bec9ab232a49b
  have hBridge2 : q11EdgeS005G009082P01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G009082P01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G009082P01AtanDown = N3.frac (65842101585) (1099511627776) := by simp only [q11EdgeS005G009082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (65842101585 : Int) * (65842101585 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4335182341129459512225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G009082P01AtanDown * q11EdgeS005G009082P01AtanDown) = N3.frac (4335182341129459512225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082P01AtanDown ^ 2) = (q11EdgeS005G009082P01AtanDown * q11EdgeS005G009082P01AtanDown) := pow_two q11EdgeS005G009082P01AtanDown
  have hBridge10 : (q11EdgeS005G009082P01AtanDown ^ 2) = N3.frac (4335182341129459512225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4335182341129459512225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4335182341129459512225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G009082P01AtanP0 * (q11EdgeS005G009082P01AtanDown ^ 2)) = N3.frac (4335182341129459512225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4335182341129459512225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (4335182341129459512225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G009082P01AtanP0 * (q11EdgeS005G009082P01AtanDown ^ 2)) = q11EdgeS005G009082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082P01AtanDown ^ 2) 0 q11EdgeS005G009082P01AtanP0 q11EdgeS005G009082P01AtanP1 q11EdgeS005G009082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_8bd6c8d564d33635 : q11EdgeS005G009082P01AtanP2 = N3.frac (18793805930840701463561347002755534924450625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G009082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082P01AtanP2_exact : (q11EdgeS005G009082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G009082P01AtanP2 := by
  have hBridge1 : q11EdgeS005G009082P01AtanP2 = N3.frac (18793805930840701463561347002755534924450625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8bd6c8d564d33635
  have hBridge2 : q11EdgeS005G009082P01AtanP1 = N3.frac (4335182341129459512225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ca4bec9ab232a49b
  have hBridge3 : q11EdgeS005G009082P01AtanDown = N3.frac (65842101585) (1099511627776) := by simp only [q11EdgeS005G009082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (65842101585 : Int) * (65842101585 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4335182341129459512225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G009082P01AtanDown * q11EdgeS005G009082P01AtanDown) = N3.frac (4335182341129459512225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082P01AtanDown ^ 2) = (q11EdgeS005G009082P01AtanDown * q11EdgeS005G009082P01AtanDown) := pow_two q11EdgeS005G009082P01AtanDown
  have hBridge10 : (q11EdgeS005G009082P01AtanDown ^ 2) = N3.frac (4335182341129459512225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4335182341129459512225 : Int) * (4335182341129459512225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (18793805930840701463561347002755534924450625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G009082P01AtanP1 * (q11EdgeS005G009082P01AtanDown ^ 2)) = N3.frac (18793805930840701463561347002755534924450625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18793805930840701463561347002755534924450625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (18793805930840701463561347002755534924450625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G009082P01AtanP1 * (q11EdgeS005G009082P01AtanDown ^ 2)) = q11EdgeS005G009082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082P01AtanDown ^ 2) 1 q11EdgeS005G009082P01AtanP1 q11EdgeS005G009082P01AtanP2 q11EdgeS005G009082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_4e458ac81d848ec6 : q11EdgeS005G009082P01AtanP3 = N3.frac (81474575593994713217541955792168568938827815908651455138596390625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G009082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082P01AtanP3_exact : (q11EdgeS005G009082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G009082P01AtanP3 := by
  have hBridge1 : q11EdgeS005G009082P01AtanP3 = N3.frac (81474575593994713217541955792168568938827815908651455138596390625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4e458ac81d848ec6
  have hBridge2 : q11EdgeS005G009082P01AtanP2 = N3.frac (18793805930840701463561347002755534924450625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8bd6c8d564d33635
  have hBridge3 : q11EdgeS005G009082P01AtanDown = N3.frac (65842101585) (1099511627776) := by simp only [q11EdgeS005G009082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (65842101585 : Int) * (65842101585 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4335182341129459512225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G009082P01AtanDown * q11EdgeS005G009082P01AtanDown) = N3.frac (4335182341129459512225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082P01AtanDown ^ 2) = (q11EdgeS005G009082P01AtanDown * q11EdgeS005G009082P01AtanDown) := pow_two q11EdgeS005G009082P01AtanDown
  have hBridge10 : (q11EdgeS005G009082P01AtanDown ^ 2) = N3.frac (4335182341129459512225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (18793805930840701463561347002755534924450625 : Int) * (4335182341129459512225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (81474575593994713217541955792168568938827815908651455138596390625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G009082P01AtanP2 * (q11EdgeS005G009082P01AtanDown ^ 2)) = N3.frac (81474575593994713217541955792168568938827815908651455138596390625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (81474575593994713217541955792168568938827815908651455138596390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (81474575593994713217541955792168568938827815908651455138596390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G009082P01AtanP2 * (q11EdgeS005G009082P01AtanDown ^ 2)) = q11EdgeS005G009082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082P01AtanDown ^ 2) 2 q11EdgeS005G009082P01AtanP2 q11EdgeS005G009082P01AtanP3 q11EdgeS005G009082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_0862f44a9e1c3893 : q11EdgeS005G009082P01AtanP4 = N3.frac (353207141366103125203184623389183588069174113176581592351592892703617111626458062890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G009082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082P01AtanP4_exact : (q11EdgeS005G009082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G009082P01AtanP4 := by
  have hBridge1 : q11EdgeS005G009082P01AtanP4 = N3.frac (353207141366103125203184623389183588069174113176581592351592892703617111626458062890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0862f44a9e1c3893
  have hBridge2 : q11EdgeS005G009082P01AtanP3 = N3.frac (81474575593994713217541955792168568938827815908651455138596390625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4e458ac81d848ec6
  have hBridge3 : q11EdgeS005G009082P01AtanDown = N3.frac (65842101585) (1099511627776) := by simp only [q11EdgeS005G009082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (65842101585 : Int) * (65842101585 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4335182341129459512225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G009082P01AtanDown * q11EdgeS005G009082P01AtanDown) = N3.frac (4335182341129459512225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082P01AtanDown ^ 2) = (q11EdgeS005G009082P01AtanDown * q11EdgeS005G009082P01AtanDown) := pow_two q11EdgeS005G009082P01AtanDown
  have hBridge10 : (q11EdgeS005G009082P01AtanDown ^ 2) = N3.frac (4335182341129459512225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (81474575593994713217541955792168568938827815908651455138596390625 : Int) * (4335182341129459512225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (353207141366103125203184623389183588069174113176581592351592892703617111626458062890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G009082P01AtanP3 * (q11EdgeS005G009082P01AtanDown ^ 2)) = N3.frac (353207141366103125203184623389183588069174113176581592351592892703617111626458062890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (353207141366103125203184623389183588069174113176581592351592892703617111626458062890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (353207141366103125203184623389183588069174113176581592351592892703617111626458062890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G009082P01AtanP3 * (q11EdgeS005G009082P01AtanDown ^ 2)) = q11EdgeS005G009082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082P01AtanDown ^ 2) 3 q11EdgeS005G009082P01AtanP3 q11EdgeS005G009082P01AtanP4 q11EdgeS005G009082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d97b19d45005bc3d : q11EdgeS005G009082P01AtanP5 = N3.frac (1531217362011146908601400347017376646765085935549862544158723369908579655739633815384829551679363686025390625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G009082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082P01AtanP5_exact : (q11EdgeS005G009082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G009082P01AtanP5 := by
  have hBridge1 : q11EdgeS005G009082P01AtanP5 = N3.frac (1531217362011146908601400347017376646765085935549862544158723369908579655739633815384829551679363686025390625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d97b19d45005bc3d
  have hBridge2 : q11EdgeS005G009082P01AtanP4 = N3.frac (353207141366103125203184623389183588069174113176581592351592892703617111626458062890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0862f44a9e1c3893
  have hBridge3 : q11EdgeS005G009082P01AtanDown = N3.frac (65842101585) (1099511627776) := by simp only [q11EdgeS005G009082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (65842101585 : Int) * (65842101585 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4335182341129459512225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G009082P01AtanDown * q11EdgeS005G009082P01AtanDown) = N3.frac (4335182341129459512225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082P01AtanDown ^ 2) = (q11EdgeS005G009082P01AtanDown * q11EdgeS005G009082P01AtanDown) := pow_two q11EdgeS005G009082P01AtanDown
  have hBridge10 : (q11EdgeS005G009082P01AtanDown ^ 2) = N3.frac (4335182341129459512225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (353207141366103125203184623389183588069174113176581592351592892703617111626458062890625 : Int) * (4335182341129459512225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1531217362011146908601400347017376646765085935549862544158723369908579655739633815384829551679363686025390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G009082P01AtanP4 * (q11EdgeS005G009082P01AtanDown ^ 2)) = N3.frac (1531217362011146908601400347017376646765085935549862544158723369908579655739633815384829551679363686025390625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1531217362011146908601400347017376646765085935549862544158723369908579655739633815384829551679363686025390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1531217362011146908601400347017376646765085935549862544158723369908579655739633815384829551679363686025390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G009082P01AtanP4 * (q11EdgeS005G009082P01AtanDown ^ 2)) = q11EdgeS005G009082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082P01AtanDown ^ 2) 4 q11EdgeS005G009082P01AtanP4 q11EdgeS005G009082P01AtanP5 q11EdgeS005G009082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_27176c49b37cc9a5 : q11EdgeS005G009082P01AtanP6 = N3.frac (6638106468221558976121946116061357205078610637432542375790723246464271158401392775337378607075160080199117767518178244277587890625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G009082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082P01AtanP6_exact : (q11EdgeS005G009082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G009082P01AtanP6 := by
  have hBridge1 : q11EdgeS005G009082P01AtanP6 = N3.frac (6638106468221558976121946116061357205078610637432542375790723246464271158401392775337378607075160080199117767518178244277587890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_27176c49b37cc9a5
  have hBridge2 : q11EdgeS005G009082P01AtanP5 = N3.frac (1531217362011146908601400347017376646765085935549862544158723369908579655739633815384829551679363686025390625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d97b19d45005bc3d
  have hBridge3 : q11EdgeS005G009082P01AtanDown = N3.frac (65842101585) (1099511627776) := by simp only [q11EdgeS005G009082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (65842101585 : Int) * (65842101585 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4335182341129459512225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G009082P01AtanDown * q11EdgeS005G009082P01AtanDown) = N3.frac (4335182341129459512225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082P01AtanDown ^ 2) = (q11EdgeS005G009082P01AtanDown * q11EdgeS005G009082P01AtanDown) := pow_two q11EdgeS005G009082P01AtanDown
  have hBridge10 : (q11EdgeS005G009082P01AtanDown ^ 2) = N3.frac (4335182341129459512225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1531217362011146908601400347017376646765085935549862544158723369908579655739633815384829551679363686025390625 : Int) * (4335182341129459512225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (6638106468221558976121946116061357205078610637432542375790723246464271158401392775337378607075160080199117767518178244277587890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G009082P01AtanP5 * (q11EdgeS005G009082P01AtanDown ^ 2)) = N3.frac (6638106468221558976121946116061357205078610637432542375790723246464271158401392775337378607075160080199117767518178244277587890625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6638106468221558976121946116061357205078610637432542375790723246464271158401392775337378607075160080199117767518178244277587890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (6638106468221558976121946116061357205078610637432542375790723246464271158401392775337378607075160080199117767518178244277587890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G009082P01AtanP5 * (q11EdgeS005G009082P01AtanDown ^ 2)) = q11EdgeS005G009082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082P01AtanDown ^ 2) 5 q11EdgeS005G009082P01AtanP5 q11EdgeS005G009082P01AtanP6 q11EdgeS005G009082P01AtanP5_exact hBridge19
def q11EdgeS005G009082P01AtanSeries : QI := ⟨((15807893802953653047253706649644174167554546252355329901279205497648624490802449062875202788388098843899215121680109834016388421198391377413676440571954405295 : Rat) / (77 * 2 ^ 520)), ((15807893803194032863189544478704934116173534698486010667700113128283167154464901373342493003085048195705088140064602547211744250529572814212564125291027030097 : Rat) / (77 * 2 ^ 520))⟩
def q11EdgeS005G009082P01AtanShifted : QI := ⟨((65969230712231755470102564973805444957172227380534315033781758037674986747502918348287783937864856922949280942819972081493558932419673778702887973398324200965214069803631739 : Rat) / (36716461181640625 * 2 ^ 520)), ((13193846142469275499709765136615927212283081304782639908505560142699836132948244035109935406505481675671531867251086121007000144916681018275035457653551493672502967548945793 : Rat) / (7343292236328125 * 2 ^ 520))⟩
def q11EdgeS005G009082P01AtanPositive : QI := ⟨((65969230712231755470102564973805444957172227380534315033781758037674986747502918348287783937864856922949280942819972081493558932419673778702887973398324200965214069803631739 : Rat) / (36716461181640625 * 2 ^ 520)), ((13193846142469275499709765136615927212283081304782639908505560142699836132948244035109935406505481675671531867251086121007000144916681018275035457653551493672502967548945793 : Rat) / (7343292236328125 * 2 ^ 520))⟩
def q11EdgeS005G009082P01AtanValue : QI := ⟨((287774752491 : Rat) / 549755813888), ((71943688123 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_8206957e4434cf71 : q11EdgeS005G009082P01AtanSeries.lo = N3.frac (15807893802953653047253706649644174167554546252355329901279205497648624490802449062875202788388098843899215121680109834016388421198391377413676440571954405295) (((77 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G009082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a3bdc09b424850a9 : q11EdgeS005G009082P01AtanSeries.hi = N3.frac (15807893803194032863189544478704934116173534698486010667700113128283167154464901373342493003085048195705088140064602547211744250529572814212564125291027030097) (((77 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G009082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082P01AtanSeries_exact : atser q11EdgeS005G009082P01AtanRatio = q11EdgeS005G009082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G009082P01AtanRatio q11EdgeS005G009082P01AtanDown q11EdgeS005G009082P01AtanUp q11EdgeS005G009082P01AtanH0 q11EdgeS005G009082P01AtanP6 q11EdgeS005G009082P01AtanSeries
    q11EdgeS005G009082P01AtanDown_exact q11EdgeS005G009082P01AtanUp_exact q11EdgeS005G009082P01AtanH0_exact q11EdgeS005G009082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G009082P01AtanDown = N3.frac (65842101585) (1099511627776) := by simp only [q11EdgeS005G009082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G009082P01AtanUp = N3.frac (32921050793) (549755813888) := by simp only [q11EdgeS005G009082P01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G009082P01AtanH0 = N3.frac (198596080081370856976631000898085173876789500393620884491371072473763194924085158437516552181995715430218958041284833745177) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f157ca35bbfae1fe
  have hBridge7 : q11EdgeS005G009082P01AtanP6 = N3.frac (6638106468221558976121946116061357205078610637432542375790723246464271158401392775337378607075160080199117767518178244277587890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_27176c49b37cc9a5
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (65842101585 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G009082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (65842101585 : Int) * (198596080081370856976631000898085173876789500393620884491371072473763194924085158437516552181995715430218958041284833745177 : Int) * (((77 * 2 ^ 440 : Nat) : Int) : Int) = (13075983279100415031113844332191950250377962558578183762658405209747913527425771365033784703885915303391228614147128647369780037805545 : Int) * 1099511627776 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G009082P01AtanDown * q11EdgeS005G009082P01AtanH0) = N3.frac (13075983279100415031113844332191950250377962558578183762658405209747913527425771365033784703885915303391228614147128647369780037805545) (((77 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (65842101585 : Int) * (6638106468221558976121946116061357205078610637432542375790723246464271158401392775337378607075160080199117767518178244277587890625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (437066880412689460392889765521608081189757559500495058691630044694321533684450129319248764894648489730607059076310305293861886833297119140625 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G009082P01AtanDown * q11EdgeS005G009082P01AtanP6) = N3.frac (437066880412689460392889765521608081189757559500495058691630044694321533684450129319248764894648489730607059076310305293861886833297119140625) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (437066880412689460392889765521608081189757559500495058691630044694321533684450129319248764894648489730607059076310305293861886833297119140625 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (33620529262514573876376135809354467783827504576961158360894618822640117975726933024557597299588345363892850698177715791835529756407470703125 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G009082P01AtanDown * q11EdgeS005G009082P01AtanP6) / (13 : Rat)) = N3.frac (33620529262514573876376135809354467783827504576961158360894618822640117975726933024557597299588345363892850698177715791835529756407470703125) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((77 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : ((13075983279100415031113844332191950250377962558578183762658405209747913527425771365033784703885915303391228614147128647369780037805545 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (33620529262514573876376135809354467783827504576961158360894618822640117975726933024557597299588345363892850698177715791835529756407470703125 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((77 * 2 ^ 520 : Nat) : Int) : Int) = (15807893802953653047253706649644174167554546252355329901279205497648624490802449062875202788388098843899215121680109834016388421198391377413676440571954405295 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G009082P01AtanDown * q11EdgeS005G009082P01AtanH0) - ((q11EdgeS005G009082P01AtanDown * q11EdgeS005G009082P01AtanP6) / (13 : Rat))) = N3.frac (15807893802953653047253706649644174167554546252355329901279205497648624490802449062875202788388098843899215121680109834016388421198391377413676440571954405295) (((77 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((77 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt37 : ((13075983279100415031113844332191950250377962558578183762658405209747913527425771365033784703885915303391228614147128647369780037805545 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (33620529262514573876376135809354467783827504576961158360894618822640117975726933024557597299588345363892850698177715791835529756407470703125 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((77 * 2 ^ 520 : Nat) : Int) : Int) = (15807893802953658224815213076888551129479460892943368610714910349667012068573747749453371050335784625769199258285295873515395940566623320085258927322442686545 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G009082P01AtanDown * q11EdgeS005G009082P01AtanH0) + ((q11EdgeS005G009082P01AtanDown * q11EdgeS005G009082P01AtanP6) / (13 : Rat))) = N3.frac (15807893802953658224815213076888551129479460892943368610714910349667012068573747749453371050335784625769199258285295873515395940566623320085258927322442686545) (((77 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((32921050793 : Int) * 1099511627776 - (65842101585 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G009082P01AtanUp - q11EdgeS005G009082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((77 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((77 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt47 : ((15807893802953658224815213076888551129479460892943368610714910349667012068573747749453371050335784625769199258285295873515395940566623320085258927322442686545 : Int) * 1099511627776 + (1 : Int) * ((77 * 2 ^ 520 : Nat) : Int)) * (((77 * 2 ^ 520 : Nat) : Int) : Int) = (15807893803194032863189544478704934116173534698486010667700113128283167154464901373342493003085048195705088140064602547211744250529572814212564125291027030097 : Int) * ((77 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G009082P01AtanDown * q11EdgeS005G009082P01AtanH0) + ((q11EdgeS005G009082P01AtanDown * q11EdgeS005G009082P01AtanP6) / (13 : Rat))) + (q11EdgeS005G009082P01AtanUp - q11EdgeS005G009082P01AtanDown)) = N3.frac (15807893803194032863189544478704934116173534698486010667700113128283167154464901373342493003085048195705088140064602547211744250529572814212564125291027030097) (((77 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G009082P01AtanSeries.lo = N3.frac (15807893802953653047253706649644174167554546252355329901279205497648624490802449062875202788388098843899215121680109834016388421198391377413676440571954405295) (((77 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8206957e4434cf71
  have hBridge52 : q11EdgeS005G009082P01AtanSeries.hi = N3.frac (15807893803194032863189544478704934116173534698486010667700113128283167154464901373342493003085048195705088140064602547211744250529572814212564125291027030097) (((77 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a3bdc09b424850a9
  have hInt53 : (((77 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt54 : (((77 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt55 : (15807893802953653047253706649644174167554546252355329901279205497648624490802449062875202788388098843899215121680109834016388421198391377413676440571954405295 : Int) * ((77 * 2 ^ 520 : Nat) : Int) = (15807893802953653047253706649644174167554546252355329901279205497648624490802449062875202788388098843899215121680109834016388421198391377413676440571954405295 : Int) * ((77 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G009082P01AtanDown * q11EdgeS005G009082P01AtanH0) - ((q11EdgeS005G009082P01AtanDown * q11EdgeS005G009082P01AtanP6) / (13 : Rat))) = q11EdgeS005G009082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((77 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt58 : (((77 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt59 : (15807893803194032863189544478704934116173534698486010667700113128283167154464901373342493003085048195705088140064602547211744250529572814212564125291027030097 : Int) * ((77 * 2 ^ 520 : Nat) : Int) = (15807893803194032863189544478704934116173534698486010667700113128283167154464901373342493003085048195705088140064602547211744250529572814212564125291027030097 : Int) * ((77 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G009082P01AtanDown * q11EdgeS005G009082P01AtanH0) + ((q11EdgeS005G009082P01AtanDown * q11EdgeS005G009082P01AtanP6) / (13 : Rat))) + (q11EdgeS005G009082P01AtanUp - q11EdgeS005G009082P01AtanDown)) = q11EdgeS005G009082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_acccab00a80426cf : q11EdgeS005G009082P01AtanShifted.lo = N3.frac (65969230712231755470102564973805444957172227380534315033781758037674986747502918348287783937864856922949280942819972081493558932419673778702887973398324200965214069803631739) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G009082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8452c953aaaf4e87 : q11EdgeS005G009082P01AtanShifted.hi = N3.frac (13193846142469275499709765136615927212283081304782639908505560142699836132948244035109935406505481675671531867251086121007000144916681018275035457653551493672502967548945793) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G009082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082P01AtanShifted_exact : atanS q11EdgeS005G009082P01AtanReduced = q11EdgeS005G009082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G009082P01AtanReduced q11EdgeS005G009082P01AtanRatio q11EdgeS005G009082P01AtanIndex q11EdgeS005G009082P01AtanSeries q11EdgeS005G009082P01AtanShifted
    q11EdgeS005G009082P01AtanIndex_exact q11EdgeS005G009082P01AtanRatio_exact q11EdgeS005G009082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G009082P01AtanSeries.lo = N3.frac (15807893802953653047253706649644174167554546252355329901279205497648624490802449062875202788388098843899215121680109834016388421198391377413676440571954405295) (((77 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8206957e4434cf71
  have hBridge9 : q11EdgeS005G009082P01AtanSeries.hi = N3.frac (15807893803194032863189544478704934116173534698486010667700113128283167154464901373342493003085048195705088140064602547211744250529572814212564125291027030097) (((77 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a3bdc09b424850a9
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((77 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt12 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt13 : ((463647609000806116214 : Int) * ((77 * 2 ^ 520 : Nat) : Int) + (15807893802953653047253706649644174167554546252355329901279205497648624490802449062875202788388098843899215121680109834016388421198391377413676440571954405295 : Int) * 1000000000000000000000) * (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) = (65969230712231755470102564973805444957172227380534315033781758037674986747502918348287783937864856922949280942819972081493558932419673778702887973398324200965214069803631739 : Int) * 1000000000000000000000 * ((77 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G009082P01AtanSeries.lo) = N3.frac (65969230712231755470102564973805444957172227380534315033781758037674986747502918348287783937864856922949280942819972081493558932419673778702887973398324200965214069803631739) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((77 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt17 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt18 : ((463647609000806116215 : Int) * ((77 * 2 ^ 520 : Nat) : Int) + (15807893803194032863189544478704934116173534698486010667700113128283167154464901373342493003085048195705088140064602547211744250529572814212564125291027030097 : Int) * 1000000000000000000000) * (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) = (13193846142469275499709765136615927212283081304782639908505560142699836132948244035109935406505481675671531867251086121007000144916681018275035457653551493672502967548945793 : Int) * 1000000000000000000000 * ((77 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G009082P01AtanSeries.hi) = N3.frac (13193846142469275499709765136615927212283081304782639908505560142699836132948244035109935406505481675671531867251086121007000144916681018275035457653551493672502967548945793) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G009082P01AtanShifted.lo = N3.frac (65969230712231755470102564973805444957172227380534315033781758037674986747502918348287783937864856922949280942819972081493558932419673778702887973398324200965214069803631739) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_acccab00a80426cf
  have hBridge21 : q11EdgeS005G009082P01AtanShifted.hi = N3.frac (13193846142469275499709765136615927212283081304782639908505560142699836132948244035109935406505481675671531867251086121007000144916681018275035457653551493672502967548945793) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8452c953aaaf4e87
  have hInt22 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt23 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt24 : (65969230712231755470102564973805444957172227380534315033781758037674986747502918348287783937864856922949280942819972081493558932419673778702887973398324200965214069803631739 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) = (65969230712231755470102564973805444957172227380534315033781758037674986747502918348287783937864856922949280942819972081493558932419673778702887973398324200965214069803631739 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G009082P01AtanSeries.lo) = q11EdgeS005G009082P01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt27 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt28 : (13193846142469275499709765136615927212283081304782639908505560142699836132948244035109935406505481675671531867251086121007000144916681018275035457653551493672502967548945793 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) = (13193846142469275499709765136615927212283081304782639908505560142699836132948244035109935406505481675671531867251086121007000144916681018275035457653551493672502967548945793 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G009082P01AtanSeries.hi) = q11EdgeS005G009082P01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G009082P01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_64b5beb1fcd9bfad : q11EdgeS005G009082P01AtanPositive.lo = N3.frac (65969230712231755470102564973805444957172227380534315033781758037674986747502918348287783937864856922949280942819972081493558932419673778702887973398324200965214069803631739) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G009082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_125b4138751b7a69 : q11EdgeS005G009082P01AtanPositive.hi = N3.frac (13193846142469275499709765136615927212283081304782639908505560142699836132948244035109935406505481675671531867251086121007000144916681018275035457653551493672502967548945793) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G009082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082P01AtanPositive_exact : atanP q11EdgeS005G009082P01AtanMagnitude = q11EdgeS005G009082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G009082P01AtanMagnitude q11EdgeS005G009082P01AtanReduced q11EdgeS005G009082P01AtanShifted q11EdgeS005G009082P01AtanPositive
    q11EdgeS005G009082P01AtanReduced_exact q11EdgeS005G009082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G009082P01AtanMagnitude = N3.frac (7939686956135980249) (13756374215625000000) := by simp only [q11EdgeS005G009082P01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (13756374215625000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (7939686956135980249 : Int) * 1 ≤ (1 : Int) * 13756374215625000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G009082P01AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G009082P01AtanShifted.lo = N3.frac (65969230712231755470102564973805444957172227380534315033781758037674986747502918348287783937864856922949280942819972081493558932419673778702887973398324200965214069803631739) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_acccab00a80426cf
  have hBridge10 : q11EdgeS005G009082P01AtanShifted.hi = N3.frac (13193846142469275499709765136615927212283081304782639908505560142699836132948244035109935406505481675671531867251086121007000144916681018275035457653551493672502967548945793) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8452c953aaaf4e87
  have hBridge11 : q11EdgeS005G009082P01AtanPositive.lo = N3.frac (65969230712231755470102564973805444957172227380534315033781758037674986747502918348287783937864856922949280942819972081493558932419673778702887973398324200965214069803631739) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_64b5beb1fcd9bfad
  have hBridge12 : q11EdgeS005G009082P01AtanPositive.hi = N3.frac (13193846142469275499709765136615927212283081304782639908505560142699836132948244035109935406505481675671531867251086121007000144916681018275035457653551493672502967548945793) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_125b4138751b7a69
  have hInt13 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt14 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt15 : (65969230712231755470102564973805444957172227380534315033781758037674986747502918348287783937864856922949280942819972081493558932419673778702887973398324200965214069803631739 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) = (65969230712231755470102564973805444957172227380534315033781758037674986747502918348287783937864856922949280942819972081493558932419673778702887973398324200965214069803631739 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G009082P01AtanShifted.lo = q11EdgeS005G009082P01AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt18 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt19 : (13193846142469275499709765136615927212283081304782639908505560142699836132948244035109935406505481675671531867251086121007000144916681018275035457653551493672502967548945793 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) = (13193846142469275499709765136615927212283081304782639908505560142699836132948244035109935406505481675671531867251086121007000144916681018275035457653551493672502967548945793 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G009082P01AtanShifted.hi = q11EdgeS005G009082P01AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G009082P01AtanValue_exact : atanI q11EdgeS005G009082P01AtanArgument = q11EdgeS005G009082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G009082P01AtanArgument q11EdgeS005G009082P01AtanMagnitude q11EdgeS005G009082P01AtanPositive q11EdgeS005G009082P01AtanValue
    q11EdgeS005G009082P01AtanMagnitude_exact q11EdgeS005G009082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G009082P01AtanArgument = N3.frac (7939686956135980249) (13756374215625000000) := by simp only [q11EdgeS005G009082P01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (13756374215625000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 13756374215625000000 ≤ (7939686956135980249 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G009082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G009082P01AtanPositive.lo = N3.frac (65969230712231755470102564973805444957172227380534315033781758037674986747502918348287783937864856922949280942819972081493558932419673778702887973398324200965214069803631739) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_64b5beb1fcd9bfad
  have hBridge10 : q11EdgeS005G009082P01AtanPositive.hi = N3.frac (13193846142469275499709765136615927212283081304782639908505560142699836132948244035109935406505481675671531867251086121007000144916681018275035457653551493672502967548945793) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_125b4138751b7a69
  have hInt11 : 0 < ((36716461181640625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt12 : (575549504982 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) ≤ (65969230712231755470102564973805444957172227380534315033781758037674986747502918348287783937864856922949280942819972081493558932419673778702887973398324200965214069803631739 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 23357511171661202952114693620675224689498028929967330128567072299255417002042861401762452702208988647008559652143102219497464869729337616220195986394640242088822024347582464 rfl
  have hInt13 : (65969230712231755470102564973805444957172227380534315033781758037674986747502918348287783937864856922949280942819972081493558932419673778702887973398324200965214069803631739 : Int) * 1099511627776 < ((575549504982 : Int)+1) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 102668027232340259043393109707187342670842689842690664266539645372445734159537108961243445852338321403300577686767960514357399507287250016332952325796335757911177975652417535 rfl
  have hBridge14 : (rdn q11EdgeS005G009082P01AtanPositive.lo) = N3.frac (575549504982) 1099511627776 := root129_rdn_cert (575549504982 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((7343292236328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt16 : ((575549504984 : Int)-1) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) < (13193846142469275499709765136615927212283081304782639908505560142699836132948244035109935406505481675671531867251086121007000144916681018275035457653551493672502967548945793 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4672045168718965910229010164985891562169581815156165365456498194663466885436428121294512462617136958293635265843264116308299439784558204833884083363220501931893814217146367 rfl
  have hInt17 : (13193846142469275499709765136615927212283081304782639908505560142699836132948244035109935406505481675671531867251086121007000144916681018275035457653551493672502967548945793 : Int) * 1099511627776 ≤ (575549504984 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 20533062512081326488872550500586621909898561939375433513564845339676763346879565951306667248292325051768192201938948430462673435618759321676745579074974698068106185782853632 rfl
  have hBridge18 : (rup q11EdgeS005G009082P01AtanPositive.hi) = N3.frac (575549504984) 1099511627776 := root129_rup_cert (575549504984 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G009082P01AtanValue.lo = N3.frac (287774752491) (549755813888) := by simp only [q11EdgeS005G009082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G009082P01AtanValue.hi = N3.frac (71943688123) (137438953472) := by simp only [q11EdgeS005G009082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (575549504982 : Int) * 549755813888 = (287774752491 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G009082P01AtanPositive.lo) = q11EdgeS005G009082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (575549504984 : Int) * 137438953472 = (71943688123 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G009082P01AtanPositive.hi) = q11EdgeS005G009082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G009082P01 : EV := ⟨⟨((132901769815 : Rat) / 1099511627776), ((33225442455 : Rat) / 274877906944)⟩, ⟨((303962074297 : Rat) / 1099511627776), ((607924148597 : Rat) / 2199023255552)⟩, ⟨((287774752491 : Rat) / 549755813888), ((71943688123 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS005G009082P01AtU_exact : edge q11EdgeS005G009082P01U q11EdgeS005G009082Y = q11EdgeS005G009082P01 := by
  refine q11Edge082_exact q11EdgeS005G009082P01U q11EdgeS005G009082Y q11EdgeS005G009082P01LogArgument q11EdgeS005G009082P01AtanArgument q11EdgeS005G009082P01LogValue q11EdgeS005G009082P01AtanValue q11EdgeS005G009082P01
    q11EdgeS005G009082P01LogArgument_exact q11EdgeS005G009082P01AtanArgument_exact q11EdgeS005G009082P01LogValue_exact q11EdgeS005G009082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G009082P01U = N3.frac (55577808692951861743) (84328596357669722500) := by simp only [q11EdgeS005G009082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G009082Y = N3.frac (38517847803750000) (33731438543067889) := by simp only [q11EdgeS005G009082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt17 : 0 < (84328596357669722500 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 84328596357669722500 ≤ (55577808692951861743 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G009082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (33731438543067889 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 33731438543067889 ≤ (38517847803750000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G009082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G009082P01LogValue.lo = N3.frac (303962074297) (549755813888) := by simp only [q11EdgeS005G009082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G009082P01LogValue.hi = N3.frac (607924148597) (1099511627776) := by simp only [q11EdgeS005G009082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (303962074297 : Int) * (1099511627776 : Int) = (303962074297 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082P01LogValue.lo) = N3.frac (303962074297) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (607924148597 : Int) * (2199023255552 : Int) = (607924148597 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082P01LogValue.hi) = N3.frac (607924148597) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G009082P01AtanValue.lo = N3.frac (287774752491) (549755813888) := by simp only [q11EdgeS005G009082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G009082P01AtanValue.hi = N3.frac (71943688123) (137438953472) := by simp only [q11EdgeS005G009082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((303962074297 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-795549553479 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082P01LogValue.lo) - (1 : Rat)) = N3.frac (-795549553479) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (84328596357669722500 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (92720272249286701288165212160000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (55577808692951861743 : Int) * (-795549553479 : Int) * (92720272249286701288165212160000 : Int) = (-44214900889019138224085392653897 : Int) * 84328596357669722500 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G009082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082P01LogValue.lo) - (1 : Rat))) = N3.frac (-44214900889019138224085392653897) (92720272249286701288165212160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (33731438543067889 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (1159003403116083766102065152 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (38517847803750000 : Int) * (287774752491 : Int) * (1159003403116083766102065152 : Int) = (692779007388135261977578125 : Int) * 33731438543067889 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G009082Y * q11EdgeS005G009082P01AtanValue.lo) = N3.frac (692779007388135261977578125) (1159003403116083766102065152) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (92720272249286701288165212160000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1159003403116083766102065152 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (92720272249286701288165212160000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-44214900889019138224085392653897 : Int) * 1159003403116083766102065152 + (692779007388135261977578125 : Int) * 92720272249286701288165212160000) * (92720272249286701288165212160000 : Int) = (11207419702031682734120857346103 : Int) * 92720272249286701288165212160000 * 1159003403116083766102065152 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G009082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G009082Y * q11EdgeS005G009082P01AtanValue.lo)) = N3.frac (11207419702031682734120857346103) (92720272249286701288165212160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((607924148597 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1591099106955 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082P01LogValue.hi) - (1 : Rat)) = N3.frac (-1591099106955) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (84328596357669722500 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (37088108899714680515266084864000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (55577808692951861743 : Int) * (-1591099106955 : Int) * (37088108899714680515266084864000 : Int) = (-17685960355574308604418385944513 : Int) * 84328596357669722500 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G009082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082P01LogValue.hi) - (1 : Rat))) = N3.frac (-17685960355574308604418385944513) (37088108899714680515266084864000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (33731438543067889 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (289750850779020941525516288 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (38517847803750000 : Int) * (71943688123 : Int) * (289750850779020941525516288 : Int) = (173194751847635656866328125 : Int) * 33731438543067889 * 137438953472 := by decide +kernel
  have hBridge72 : (q11EdgeS005G009082Y * q11EdgeS005G009082P01AtanValue.hi) = N3.frac (173194751847635656866328125) (289750850779020941525516288) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (37088108899714680515266084864000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (289750850779020941525516288 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (37088108899714680515266084864000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-17685960355574308604418385944513 : Int) * 289750850779020941525516288 + (173194751847635656866328125 : Int) * 37088108899714680515266084864000) * (37088108899714680515266084864000 : Int) = (4482967880923055474471614055487 : Int) * 37088108899714680515266084864000 * 289750850779020941525516288 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G009082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G009082Y * q11EdgeS005G009082P01AtanValue.hi)) = N3.frac (4482967880923055474471614055487) (37088108899714680515266084864000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (92720272249286701288165212160000 : Nat) := by decide +kernel
  have hInt79 : (132901769815 : Int) * 92720272249286701288165212160000 ≤ (11207419702031682734120857346103 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (11207419702031682734120857346103 : Int) * 1099511627776 < ((132901769815 : Int)+1) * 92720272249286701288165212160000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G009082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G009082Y * q11EdgeS005G009082P01AtanValue.lo))) = N3.frac (132901769815) 1099511627776 := root129_rdn_cert (132901769815 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (37088108899714680515266084864000 : Nat) := by decide +kernel
  have hInt83 : ((132901769820 : Int)-1) * 37088108899714680515266084864000 < (4482967880923055474471614055487 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (4482967880923055474471614055487 : Int) * 1099511627776 ≤ (132901769820 : Int) * 37088108899714680515266084864000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G009082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G009082Y * q11EdgeS005G009082P01AtanValue.hi))) = N3.frac (132901769820) 1099511627776 := root129_rup_cert (132901769820 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G009082P01.g.lo = N3.frac (132901769815) (1099511627776) := by simp only [q11EdgeS005G009082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (132901769815 : Int) * 1099511627776 = (132901769815 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G009082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G009082Y * q11EdgeS005G009082P01AtanValue.lo))) = q11EdgeS005G009082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G009082P01.g.hi = N3.frac (33225442455) (274877906944) := by simp only [q11EdgeS005G009082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (132901769820 : Int) * 274877906944 = (33225442455 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G009082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G009082Y * q11EdgeS005G009082P01AtanValue.hi))) = q11EdgeS005G009082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G009082P01.l.lo = N3.frac (303962074297) (1099511627776) := by simp only [q11EdgeS005G009082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (303962074297 : Int) * 1099511627776 = (303962074297 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082P01LogValue.lo) = q11EdgeS005G009082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G009082P01.l.hi = N3.frac (607924148597) (2199023255552) := by simp only [q11EdgeS005G009082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (607924148597 : Int) * 2199023255552 = (607924148597 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082P01LogValue.hi) = q11EdgeS005G009082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G009082P01.a.lo = N3.frac (287774752491) (549755813888) := by simp only [q11EdgeS005G009082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (287774752491 : Int) * 549755813888 = (287774752491 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G009082P01AtanValue.lo = q11EdgeS005G009082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G009082P01.a.hi = N3.frac (71943688123) (137438953472) := by simp only [q11EdgeS005G009082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (71943688123 : Int) * 137438953472 = (71943688123 : Int) * 137438953472 := by decide +kernel
  have hBridge115 : q11EdgeS005G009082P01AtanValue.hi = q11EdgeS005G009082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G009082P01_exact : edge (q11EdgeS005G009082X - pinnedEdge 1) q11EdgeS005G009082Y = q11EdgeS005G009082P01 := by
  rw [q11EdgeS005G009082P01U_exact]
  exact q11EdgeS005G009082P01AtU_exact

end Li2Lean.P0.Q11Data
end
