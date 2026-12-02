/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G027.Coordinates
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

def q11EdgeS005G027082F03U : Rat := ((49104756508567623252861 : Rat) / 13704999256244439445000)
def q11EdgeS005G027082F03LogArgument : Rat := ((2492921188765303688421264459895964502744685321 : Rat) / 187827004613660638359783856482271908025000000)
def q11EdgeS005G027082F03AtanArgument : Rat := ((49104756508567623252861 : Rat) / 9035711206075000000000)
theorem q11EdgeS005G027082F03U_exact : q11EdgeS005G027082X + frequencyEdge 3 = q11EdgeS005G027082F03U := by
  have hBridge1 : q11EdgeS005G027082X = N3.frac (1137259111712085195361) (13704999256244439445000) := by simp only [q11EdgeS005G027082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (13704999256244439445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (13704999256244439445000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1137259111712085195361 : Int) * 2 + (7 : Int) * 13704999256244439445000) * (13704999256244439445000 : Int) = (49104756508567623252861 : Int) * 13704999256244439445000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G027082X + frequencyEdge 3) = N3.frac (49104756508567623252861) (13704999256244439445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G027082F03U = N3.frac (49104756508567623252861) (13704999256244439445000) := by simp only [q11EdgeS005G027082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (13704999256244439445000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (13704999256244439445000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (49104756508567623252861 : Int) * 13704999256244439445000 = (49104756508567623252861 : Int) * 13704999256244439445000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G027082X + frequencyEdge 3) = q11EdgeS005G027082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G027082F03LogArgument_exact : q11EdgeS005G027082F03U ^ 2 + q11EdgeS005G027082Y ^ 2 = q11EdgeS005G027082F03LogArgument := by
  have hBridge1 : q11EdgeS005G027082F03U = N3.frac (49104756508567623252861) (13704999256244439445000) := by simp only [q11EdgeS005G027082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (13704999256244439445000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (13704999256244439445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (187827004613660638359783856482271908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (49104756508567623252861 : Int) * (49104756508567623252861 : Int) * (187827004613660638359783856482271908025000000 : Int) = (2411277111765714357304358834895964502744685321 : Int) * 13704999256244439445000 * 13704999256244439445000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G027082F03U * q11EdgeS005G027082F03U) = N3.frac (2411277111765714357304358834895964502744685321) (187827004613660638359783856482271908025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082F03U ^ 2) = (q11EdgeS005G027082F03U * q11EdgeS005G027082F03U) := pow_two q11EdgeS005G027082F03U
  have hBridge8 : (q11EdgeS005G027082F03U ^ 2) = N3.frac (2411277111765714357304358834895964502744685321) (187827004613660638359783856482271908025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082Y = N3.frac (1807142241215000000) (2740999851248887889) := by simp only [q11EdgeS005G027082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (7513080184546425534391354259290876321 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1807142241215000000 : Int) * (1807142241215000000 : Int) * (7513080184546425534391354259290876321 : Int) = (3265763079983573244676225000000000000 : Int) * 2740999851248887889 * 2740999851248887889 := by decide +kernel
  have hBridge14 : (q11EdgeS005G027082Y * q11EdgeS005G027082Y) = N3.frac (3265763079983573244676225000000000000) (7513080184546425534391354259290876321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G027082Y ^ 2) = (q11EdgeS005G027082Y * q11EdgeS005G027082Y) := pow_two q11EdgeS005G027082Y
  have hBridge16 : (q11EdgeS005G027082Y ^ 2) = N3.frac (3265763079983573244676225000000000000) (7513080184546425534391354259290876321) := hBridge15.trans hBridge14
  have hInt17 : (187827004613660638359783856482271908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (7513080184546425534391354259290876321 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (187827004613660638359783856482271908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((2411277111765714357304358834895964502744685321 : Int) * 7513080184546425534391354259290876321 + (3265763079983573244676225000000000000 : Int) * 187827004613660638359783856482271908025000000) * (187827004613660638359783856482271908025000000 : Int) = (2492921188765303688421264459895964502744685321 : Int) * 187827004613660638359783856482271908025000000 * 7513080184546425534391354259290876321 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G027082F03U ^ 2) + (q11EdgeS005G027082Y ^ 2)) = N3.frac (2492921188765303688421264459895964502744685321) (187827004613660638359783856482271908025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G027082F03LogArgument = N3.frac (2492921188765303688421264459895964502744685321) (187827004613660638359783856482271908025000000) := by simp only [q11EdgeS005G027082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (187827004613660638359783856482271908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (187827004613660638359783856482271908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2492921188765303688421264459895964502744685321 : Int) * 187827004613660638359783856482271908025000000 = (2492921188765303688421264459895964502744685321 : Int) * 187827004613660638359783856482271908025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G027082F03U ^ 2) + (q11EdgeS005G027082Y ^ 2)) = q11EdgeS005G027082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G027082F03AtanArgument_exact : q11EdgeS005G027082F03U / q11EdgeS005G027082Y = q11EdgeS005G027082F03AtanArgument := by
  have hBridge1 : q11EdgeS005G027082F03U = N3.frac (49104756508567623252861) (13704999256244439445000) := by simp only [q11EdgeS005G027082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G027082Y = N3.frac (1807142241215000000) (2740999851248887889) := by simp only [q11EdgeS005G027082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (13704999256244439445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (9035711206075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1807142241215000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (49104756508567623252861 : Int) * 2740999851248887889 * (9035711206075000000000 : Int) = (49104756508567623252861 : Int) * 13704999256244439445000 * (1807142241215000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G027082F03U / q11EdgeS005G027082Y) = N3.frac (49104756508567623252861) (9035711206075000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G027082F03AtanArgument = N3.frac (49104756508567623252861) (9035711206075000000000) := by simp only [q11EdgeS005G027082F03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (9035711206075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (9035711206075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (49104756508567623252861 : Int) * 9035711206075000000000 = (49104756508567623252861 : Int) * 9035711206075000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G027082F03U / q11EdgeS005G027082Y) = q11EdgeS005G027082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G027082F03LogK : Int := 4
def q11EdgeS005G027082F03LogDown : Rat := ((456037298759 : Rat) / 549755813888)
def q11EdgeS005G027082F03LogUp : Rat := ((912074597519 : Rat) / 1099511627776)
def q11EdgeS005G027082F03LogY : Rat := ((-93718515129 : Rat) / 1005793112647)
theorem q11EdgeS005G027082F03LogK_exact : logRed q11EdgeS005G027082F03LogArgument = q11EdgeS005G027082F03LogK := by
  have hBridge1 : q11EdgeS005G027082F03LogArgument = N3.frac (2492921188765303688421264459895964502744685321) (187827004613660638359783856482271908025000000) := by simp only [q11EdgeS005G027082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (187827004613660638359783856482271908025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-67424423661849821799697759536494398554390919 : Int) * 2492921188765303688421264459895964502744685321 + (894886093363645180880140356178786000282938539 : Int) * 187827004613660638359783856482271908025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G027082F03LogArgument.num = (2492921188765303688421264459895964502744685321 : Int) ∧ q11EdgeS005G027082F03LogArgument.den = (187827004613660638359783856482271908025000000 : Nat) := N3.canonical hInt2 (-67424423661849821799697759536494398554390919) (894886093363645180880140356178786000282938539) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 150 ≤ 2492921188765303688421264459895964502744685321 := by decide +kernel
  have hInt6 : (2492921188765303688421264459895964502744685321 : Nat) < 2 ^ (150 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 2492921188765303688421264459895964502744685321 = 150 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 147 ≤ 187827004613660638359783856482271908025000000 := by decide +kernel
  have hInt9 : (187827004613660638359783856482271908025000000 : Nat) < 2 ^ (147 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 187827004613660638359783856482271908025000000 = 147 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (187827004613660638359783856482271908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1502616036909285106878270851858175264200000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2492921188765303688421264459895964502744685321 : Int) * 1 * (1502616036909285106878270851858175264200000000 : Int) = (2492921188765303688421264459895964502744685321 : Int) * 187827004613660638359783856482271908025000000 * (8 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G027082F03LogArgument / pow2z (3 : Int)) = N3.frac (2492921188765303688421264459895964502744685321) (1502616036909285106878270851858175264200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3 : Int) := by decide +kernel
  have hInt40 : 0 < (1502616036909285106878270851858175264200000000 : Int) := by decide +kernel
  have hInt41 : (4 : Int) * 1502616036909285106878270851858175264200000000 < (2492921188765303688421264459895964502744685321 : Int) * 3 := by decide +kernel
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS005G027082F03LogArgument / pow2z (3 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (150 : Int) - 147 = 3 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G027082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G027082F03LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2492921188765303688421264459895964502744685321 : Int) - (Nat.log2 187827004613660638359783856482271908025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS005G027082F03LogArgument (3) he hBridge42
theorem q11EdgeS005G027082F03LogDown_exact : rdn (q11EdgeS005G027082F03LogArgument / pow2z q11EdgeS005G027082F03LogK) = q11EdgeS005G027082F03LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G027082F03LogK = pow2z (4 : Int) := by simp only [q11EdgeS005G027082F03LogK]
  have hBridge8 : pow2z q11EdgeS005G027082F03LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082F03LogArgument = N3.frac (2492921188765303688421264459895964502744685321) (187827004613660638359783856482271908025000000) := by simp only [q11EdgeS005G027082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (187827004613660638359783856482271908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3005232073818570213756541703716350528400000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2492921188765303688421264459895964502744685321 : Int) * 1 * (3005232073818570213756541703716350528400000000 : Int) = (2492921188765303688421264459895964502744685321 : Int) * 187827004613660638359783856482271908025000000 * (16 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G027082F03LogArgument / pow2z q11EdgeS005G027082F03LogK) = N3.frac (2492921188765303688421264459895964502744685321) (3005232073818570213756541703716350528400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3005232073818570213756541703716350528400000000 : Nat) := by decide +kernel
  have hInt17 : (912074597518 : Int) * 3005232073818570213756541703716350528400000000 ≤ (2492921188765303688421264459895964502744685321 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (2492921188765303688421264459895964502744685321 : Int) * 1099511627776 < ((912074597518 : Int)+1) * 3005232073818570213756541703716350528400000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G027082F03LogArgument / pow2z q11EdgeS005G027082F03LogK)) = N3.frac (912074597518) 1099511627776 := root129_rdn_cert (912074597518 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G027082F03LogDown = N3.frac (456037298759) (549755813888) := by simp only [q11EdgeS005G027082F03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (912074597518 : Int) * 549755813888 = (456037298759 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G027082F03LogArgument / pow2z q11EdgeS005G027082F03LogK)) = q11EdgeS005G027082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G027082F03LogUp_exact : rup (q11EdgeS005G027082F03LogArgument / pow2z q11EdgeS005G027082F03LogK) = q11EdgeS005G027082F03LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G027082F03LogK = pow2z (4 : Int) := by simp only [q11EdgeS005G027082F03LogK]
  have hBridge8 : pow2z q11EdgeS005G027082F03LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082F03LogArgument = N3.frac (2492921188765303688421264459895964502744685321) (187827004613660638359783856482271908025000000) := by simp only [q11EdgeS005G027082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (187827004613660638359783856482271908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3005232073818570213756541703716350528400000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2492921188765303688421264459895964502744685321 : Int) * 1 * (3005232073818570213756541703716350528400000000 : Int) = (2492921188765303688421264459895964502744685321 : Int) * 187827004613660638359783856482271908025000000 * (16 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G027082F03LogArgument / pow2z q11EdgeS005G027082F03LogK) = N3.frac (2492921188765303688421264459895964502744685321) (3005232073818570213756541703716350528400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3005232073818570213756541703716350528400000000 : Nat) := by decide +kernel
  have hInt17 : ((912074597519 : Int)-1) * 3005232073818570213756541703716350528400000000 < (2492921188765303688421264459895964502744685321 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (2492921188765303688421264459895964502744685321 : Int) * 1099511627776 ≤ (912074597519 : Int) * 3005232073818570213756541703716350528400000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G027082F03LogArgument / pow2z q11EdgeS005G027082F03LogK)) = N3.frac (912074597519) 1099511627776 := root129_rup_cert (912074597519 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G027082F03LogUp = N3.frac (912074597519) (1099511627776) := by simp only [q11EdgeS005G027082F03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (912074597519 : Int) * 1099511627776 = (912074597519 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G027082F03LogArgument / pow2z q11EdgeS005G027082F03LogK)) = q11EdgeS005G027082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G027082F03LogY_exact : logCoordinate q11EdgeS005G027082F03LogDown = q11EdgeS005G027082F03LogY := by
  have hBridge1 : q11EdgeS005G027082F03LogDown = N3.frac (456037298759) (549755813888) := by simp only [q11EdgeS005G027082F03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((456037298759 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-93718515129 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G027082F03LogDown - (1 : Rat)) = N3.frac (-93718515129) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((456037298759 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1005793112647 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G027082F03LogDown + (1 : Rat)) = N3.frac (1005793112647) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1005793112647 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1005793112647 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-93718515129 : Int) * 549755813888 * (1005793112647 : Int) = (-93718515129 : Int) * 549755813888 * (1005793112647 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G027082F03LogDown - (1 : Rat)) / (q11EdgeS005G027082F03LogDown + (1 : Rat))) = N3.frac (-93718515129) (1005793112647) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G027082F03LogDown = ((q11EdgeS005G027082F03LogDown - (1 : Rat)) / (q11EdgeS005G027082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G027082F03LogDown = N3.frac (-93718515129) (1005793112647) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G027082F03LogY = N3.frac (-93718515129) (1005793112647) := by simp only [q11EdgeS005G027082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1005793112647 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1005793112647 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-93718515129 : Int) * 1005793112647 = (-93718515129 : Int) * 1005793112647 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G027082F03LogDown = q11EdgeS005G027082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G027082F03LogH0 : Rat := ((409080657559574284778641306048744356848613078887881725094949533772270248000352541824322680822251382647648836981738720978508 : Rat) / 407893987157795012827277447120002952531821383111465760735505769656282318624439212181002295771636071781468956944835703738865)
def q11EdgeS005G027082F03LogH1 : Rat := ((405322363901934232035737310979300341385476958536546218650749340171927487680960688732877567913212769 : Rat) / 1209626362666782040742279351118382165678472651283580367485468524362513534022455201779857030984245955)
def q11EdgeS005G027082F03LogH2 : Rat := ((80213208290032027627583154713183905673108470094267039898418810190894131808 : Rat) / 398577403640810766227939982526591105076497507343081796268815071976157643665)
def q11EdgeS005G027082F03LogH3 : Rat := ((11333678481335017479008731911436642999405534381015 : Rat) / 78799843453880971584776915750538308581230776513837)
def q11EdgeS005G027082F03LogH4 : Rat := ((11206866080631410561792468 : Rat) / 100150358759365942303314291)
def q11EdgeS005G027082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G027082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G027082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G027082F03LogP1 : Rat := ((8783160077984601886641 : Rat) / 1011619785448140831346609)
def q11EdgeS005G027082F03LogP2 : Rat := ((77143900955502477894937662537891016614262881 : Rat) / 1023374590310142488113985918838159851704295798881)
def q11EdgeS005G027082F03LogP3 : Rat := ((677567231132367547745025660332008897621231528289850545782136072721 : Rat) / 1035265983482625366825818136432704169029863655436576094204714472665344529)
def q11EdgeS005G027082F03LogP4 : Rat := ((5951181454632376121943548353479458025181433821888574577782376905373670681673078974420161 : Rat) / 1047295552092451983326648788847084126128547750029073911242829891222955440712082425783426000852161)
def q11EdgeS005G027082F03LogP5 : Rat := ((52270179369169417153876625824746196554904713754461064801372281720411589401168626098058004419705876899626969201 : Rat) / 1059464901708558474876045317194812863719016579510300677235079921185148879543997953716889079926327459172646641415157672049)
def q11EdgeS005G027082F03LogP6 : Rat := ((459097352704383186617235829086243266632630348140243400718949386454724854544180822092835420315776031484974054872419802141429400343841 : Rat) / 1071775656556247538848259650290218707170319069559752508715214280490614560384391048119148693934770997840696086705306772588829544347330718270231841)
theorem q11EdgeS005G027082F03LogH6_exact : hsum (q11EdgeS005G027082F03LogY ^ 2) 6 0 = q11EdgeS005G027082F03LogH6 := by
  have hBridge1 : q11EdgeS005G027082F03LogY = N3.frac (-93718515129) (1005793112647) := by simp only [q11EdgeS005G027082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1005793112647 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1005793112647 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1011619785448140831346609 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-93718515129 : Int) * (-93718515129 : Int) * (1011619785448140831346609 : Int) = (8783160077984601886641 : Int) * 1005793112647 * 1005793112647 := by decide +kernel
  have hBridge6 : (q11EdgeS005G027082F03LogY * q11EdgeS005G027082F03LogY) = N3.frac (8783160077984601886641) (1011619785448140831346609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082F03LogY ^ 2) = (q11EdgeS005G027082F03LogY * q11EdgeS005G027082F03LogY) := pow_two q11EdgeS005G027082F03LogY
  have hBridge8 : (q11EdgeS005G027082F03LogY ^ 2) = N3.frac (8783160077984601886641) (1011619785448140831346609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082F03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G027082F03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G027082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G027082F03LogH5_exact : hsum (q11EdgeS005G027082F03LogY ^ 2) 5 1 = q11EdgeS005G027082F03LogH5 := by
  have hBridge1 : q11EdgeS005G027082F03LogY = N3.frac (-93718515129) (1005793112647) := by simp only [q11EdgeS005G027082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1005793112647 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1005793112647 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1011619785448140831346609 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-93718515129 : Int) * (-93718515129 : Int) * (1011619785448140831346609 : Int) = (8783160077984601886641 : Int) * 1005793112647 * 1005793112647 := by decide +kernel
  have hBridge6 : (q11EdgeS005G027082F03LogY * q11EdgeS005G027082F03LogY) = N3.frac (8783160077984601886641) (1011619785448140831346609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082F03LogY ^ 2) = (q11EdgeS005G027082F03LogY * q11EdgeS005G027082F03LogY) := pow_two q11EdgeS005G027082F03LogY
  have hBridge8 : (q11EdgeS005G027082F03LogY ^ 2) = N3.frac (8783160077984601886641) (1011619785448140831346609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082F03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G027082F03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G027082F03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G027082F03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1011619785448140831346609 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (8783160077984601886641 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1011619785448140831346609 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G027082F03LogY ^ 2) * q11EdgeS005G027082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G027082F03LogY ^ 2) * q11EdgeS005G027082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G027082F03LogY ^ 2) * q11EdgeS005G027082F03LogH6)) = q11EdgeS005G027082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G027082F03LogY ^ 2) 5 0 q11EdgeS005G027082F03LogH6 q11EdgeS005G027082F03LogH5 q11EdgeS005G027082F03LogH6_exact hBridge32
theorem q11EdgeS005G027082F03LogH4_exact : hsum (q11EdgeS005G027082F03LogY ^ 2) 4 2 = q11EdgeS005G027082F03LogH4 := by
  have hBridge1 : q11EdgeS005G027082F03LogY = N3.frac (-93718515129) (1005793112647) := by simp only [q11EdgeS005G027082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1005793112647 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1005793112647 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1011619785448140831346609 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-93718515129 : Int) * (-93718515129 : Int) * (1011619785448140831346609 : Int) = (8783160077984601886641 : Int) * 1005793112647 * 1005793112647 := by decide +kernel
  have hBridge6 : (q11EdgeS005G027082F03LogY * q11EdgeS005G027082F03LogY) = N3.frac (8783160077984601886641) (1011619785448140831346609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082F03LogY ^ 2) = (q11EdgeS005G027082F03LogY * q11EdgeS005G027082F03LogY) := pow_two q11EdgeS005G027082F03LogY
  have hBridge8 : (q11EdgeS005G027082F03LogY ^ 2) = N3.frac (8783160077984601886641) (1011619785448140831346609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082F03LogH4 = N3.frac (11206866080631410561792468) (100150358759365942303314291) := by simp only [q11EdgeS005G027082F03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G027082F03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G027082F03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1011619785448140831346609 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (11127817639929549144812699 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (8783160077984601886641 : Int) * (1 : Int) * (11127817639929549144812699 : Int) = (8783160077984601886641 : Int) * 1011619785448140831346609 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G027082F03LogY ^ 2) * q11EdgeS005G027082F03LogH5) = N3.frac (8783160077984601886641) (11127817639929549144812699) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (11127817639929549144812699 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100150358759365942303314291 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 11127817639929549144812699 + (8783160077984601886641 : Int) * 9) * (100150358759365942303314291 : Int) = (11206866080631410561792468 : Int) * 9 * 11127817639929549144812699 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G027082F03LogY ^ 2) * q11EdgeS005G027082F03LogH5)) = N3.frac (11206866080631410561792468) (100150358759365942303314291) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (100150358759365942303314291 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (100150358759365942303314291 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11206866080631410561792468 : Int) * 100150358759365942303314291 = (11206866080631410561792468 : Int) * 100150358759365942303314291 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G027082F03LogY ^ 2) * q11EdgeS005G027082F03LogH5)) = q11EdgeS005G027082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G027082F03LogY ^ 2) 4 1 q11EdgeS005G027082F03LogH5 q11EdgeS005G027082F03LogH4 q11EdgeS005G027082F03LogH5_exact hBridge32
theorem q11EdgeS005G027082F03LogH3_exact : hsum (q11EdgeS005G027082F03LogY ^ 2) 3 3 = q11EdgeS005G027082F03LogH3 := by
  have hBridge1 : q11EdgeS005G027082F03LogY = N3.frac (-93718515129) (1005793112647) := by simp only [q11EdgeS005G027082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1005793112647 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1005793112647 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1011619785448140831346609 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-93718515129 : Int) * (-93718515129 : Int) * (1011619785448140831346609 : Int) = (8783160077984601886641 : Int) * 1005793112647 * 1005793112647 := by decide +kernel
  have hBridge6 : (q11EdgeS005G027082F03LogY * q11EdgeS005G027082F03LogY) = N3.frac (8783160077984601886641) (1011619785448140831346609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082F03LogY ^ 2) = (q11EdgeS005G027082F03LogY * q11EdgeS005G027082F03LogY) := pow_two q11EdgeS005G027082F03LogY
  have hBridge8 : (q11EdgeS005G027082F03LogY ^ 2) = N3.frac (8783160077984601886641) (1011619785448140831346609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082F03LogH3 = N3.frac (11333678481335017479008731911436642999405534381015) (78799843453880971584776915750538308581230776513837) := by simp only [q11EdgeS005G027082F03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G027082F03LogH4 = N3.frac (11206866080631410561792468) (100150358759365942303314291) := by simp only [q11EdgeS005G027082F03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1011619785448140831346609 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (100150358759365942303314291 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (11257120493411567369253845107219758368747253787691 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (8783160077984601886641 : Int) * (11206866080631410561792468 : Int) * (11257120493411567369253845107219758368747253787691 : Int) = (10936855417635729964983829173840661522611513332 : Int) * 1011619785448140831346609 * 100150358759365942303314291 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G027082F03LogY ^ 2) * q11EdgeS005G027082F03LogH4) = N3.frac (10936855417635729964983829173840661522611513332) (11257120493411567369253845107219758368747253787691) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (11257120493411567369253845107219758368747253787691 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (78799843453880971584776915750538308581230776513837 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 11257120493411567369253845107219758368747253787691 + (10936855417635729964983829173840661522611513332 : Int) * 7) * (78799843453880971584776915750538308581230776513837 : Int) = (11333678481335017479008731911436642999405534381015 : Int) * 7 * 11257120493411567369253845107219758368747253787691 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G027082F03LogY ^ 2) * q11EdgeS005G027082F03LogH4)) = N3.frac (11333678481335017479008731911436642999405534381015) (78799843453880971584776915750538308581230776513837) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (78799843453880971584776915750538308581230776513837 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (78799843453880971584776915750538308581230776513837 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11333678481335017479008731911436642999405534381015 : Int) * 78799843453880971584776915750538308581230776513837 = (11333678481335017479008731911436642999405534381015 : Int) * 78799843453880971584776915750538308581230776513837 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G027082F03LogY ^ 2) * q11EdgeS005G027082F03LogH4)) = q11EdgeS005G027082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G027082F03LogY ^ 2) 3 2 q11EdgeS005G027082F03LogH4 q11EdgeS005G027082F03LogH3 q11EdgeS005G027082F03LogH4_exact hBridge32
theorem q11EdgeS005G027082F03LogH2_exact : hsum (q11EdgeS005G027082F03LogY ^ 2) 2 4 = q11EdgeS005G027082F03LogH2 := by
  have hBridge1 : q11EdgeS005G027082F03LogY = N3.frac (-93718515129) (1005793112647) := by simp only [q11EdgeS005G027082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1005793112647 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1005793112647 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1011619785448140831346609 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-93718515129 : Int) * (-93718515129 : Int) * (1011619785448140831346609 : Int) = (8783160077984601886641 : Int) * 1005793112647 * 1005793112647 := by decide +kernel
  have hBridge6 : (q11EdgeS005G027082F03LogY * q11EdgeS005G027082F03LogY) = N3.frac (8783160077984601886641) (1011619785448140831346609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082F03LogY ^ 2) = (q11EdgeS005G027082F03LogY * q11EdgeS005G027082F03LogY) := pow_two q11EdgeS005G027082F03LogY
  have hBridge8 : (q11EdgeS005G027082F03LogY ^ 2) = N3.frac (8783160077984601886641) (1011619785448140831346609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082F03LogH2 = N3.frac (80213208290032027627583154713183905673108470094267039898418810190894131808) (398577403640810766227939982526591105076497507343081796268815071976157643665) := by simp only [q11EdgeS005G027082F03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G027082F03LogH3 = N3.frac (11333678481335017479008731911436642999405534381015) (78799843453880971584776915750538308581230776513837) := by simp only [q11EdgeS005G027082F03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1011619785448140831346609 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (78799843453880971584776915750538308581230776513837 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (79715480728162153245587996505318221015299501468616359253763014395231528733 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (8783160077984601886641 : Int) * (11333678481335017479008731911436642999405534381015 : Int) * (79715480728162153245587996505318221015299501468616359253763014395231528733 : Int) = (99545512373974876399031641573136931561793725130136128931159159132520615 : Int) * 1011619785448140831346609 * 78799843453880971584776915750538308581230776513837 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G027082F03LogY ^ 2) * q11EdgeS005G027082F03LogH3) = N3.frac (99545512373974876399031641573136931561793725130136128931159159132520615) (79715480728162153245587996505318221015299501468616359253763014395231528733) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (79715480728162153245587996505318221015299501468616359253763014395231528733 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (398577403640810766227939982526591105076497507343081796268815071976157643665 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 79715480728162153245587996505318221015299501468616359253763014395231528733 + (99545512373974876399031641573136931561793725130136128931159159132520615 : Int) * 5) * (398577403640810766227939982526591105076497507343081796268815071976157643665 : Int) = (80213208290032027627583154713183905673108470094267039898418810190894131808 : Int) * 5 * 79715480728162153245587996505318221015299501468616359253763014395231528733 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G027082F03LogY ^ 2) * q11EdgeS005G027082F03LogH3)) = N3.frac (80213208290032027627583154713183905673108470094267039898418810190894131808) (398577403640810766227939982526591105076497507343081796268815071976157643665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (398577403640810766227939982526591105076497507343081796268815071976157643665 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (398577403640810766227939982526591105076497507343081796268815071976157643665 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (80213208290032027627583154713183905673108470094267039898418810190894131808 : Int) * 398577403640810766227939982526591105076497507343081796268815071976157643665 = (80213208290032027627583154713183905673108470094267039898418810190894131808 : Int) * 398577403640810766227939982526591105076497507343081796268815071976157643665 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G027082F03LogY ^ 2) * q11EdgeS005G027082F03LogH3)) = q11EdgeS005G027082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G027082F03LogY ^ 2) 2 3 q11EdgeS005G027082F03LogH3 q11EdgeS005G027082F03LogH2 q11EdgeS005G027082F03LogH3_exact hBridge32
theorem q11EdgeS005G027082F03LogH1_exact : hsum (q11EdgeS005G027082F03LogY ^ 2) 1 5 = q11EdgeS005G027082F03LogH1 := by
  have hBridge1 : q11EdgeS005G027082F03LogY = N3.frac (-93718515129) (1005793112647) := by simp only [q11EdgeS005G027082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1005793112647 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1005793112647 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1011619785448140831346609 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-93718515129 : Int) * (-93718515129 : Int) * (1011619785448140831346609 : Int) = (8783160077984601886641 : Int) * 1005793112647 * 1005793112647 := by decide +kernel
  have hBridge6 : (q11EdgeS005G027082F03LogY * q11EdgeS005G027082F03LogY) = N3.frac (8783160077984601886641) (1011619785448140831346609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082F03LogY ^ 2) = (q11EdgeS005G027082F03LogY * q11EdgeS005G027082F03LogY) := pow_two q11EdgeS005G027082F03LogY
  have hBridge8 : (q11EdgeS005G027082F03LogY ^ 2) = N3.frac (8783160077984601886641) (1011619785448140831346609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082F03LogH1 = N3.frac (405322363901934232035737310979300341385476958536546218650749340171927487680960688732877567913212769) (1209626362666782040742279351118382165678472651283580367485468524362513534022455201779857030984245955) := by simp only [q11EdgeS005G027082F03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G027082F03LogH2 = N3.frac (80213208290032027627583154713183905673108470094267039898418810190894131808) (398577403640810766227939982526591105076497507343081796268815071976157643665) := by simp only [q11EdgeS005G027082F03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1011619785448140831346609 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (398577403640810766227939982526591105076497507343081796268815071976157643665 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (403208787555594013580759783706127388559490883761193455828489508120837844674151733926619010328081985 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (8783160077984601886641 : Int) * (80213208290032027627583154713183905673108470094267039898418810190894131808 : Int) * (403208787555594013580759783706127388559490883761193455828489508120837844674151733926619010328081985 : Int) = (704525448780072818325842424390984275328691591784254274086610683696547668936318268752852528376928 : Int) * 1011619785448140831346609 * 398577403640810766227939982526591105076497507343081796268815071976157643665 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G027082F03LogY ^ 2) * q11EdgeS005G027082F03LogH2) = N3.frac (704525448780072818325842424390984275328691591784254274086610683696547668936318268752852528376928) (403208787555594013580759783706127388559490883761193455828489508120837844674151733926619010328081985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (403208787555594013580759783706127388559490883761193455828489508120837844674151733926619010328081985 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1209626362666782040742279351118382165678472651283580367485468524362513534022455201779857030984245955 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 403208787555594013580759783706127388559490883761193455828489508120837844674151733926619010328081985 + (704525448780072818325842424390984275328691591784254274086610683696547668936318268752852528376928 : Int) * 3) * (1209626362666782040742279351118382165678472651283580367485468524362513534022455201779857030984245955 : Int) = (405322363901934232035737310979300341385476958536546218650749340171927487680960688732877567913212769 : Int) * 3 * 403208787555594013580759783706127388559490883761193455828489508120837844674151733926619010328081985 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G027082F03LogY ^ 2) * q11EdgeS005G027082F03LogH2)) = N3.frac (405322363901934232035737310979300341385476958536546218650749340171927487680960688732877567913212769) (1209626362666782040742279351118382165678472651283580367485468524362513534022455201779857030984245955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1209626362666782040742279351118382165678472651283580367485468524362513534022455201779857030984245955 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1209626362666782040742279351118382165678472651283580367485468524362513534022455201779857030984245955 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (405322363901934232035737310979300341385476958536546218650749340171927487680960688732877567913212769 : Int) * 1209626362666782040742279351118382165678472651283580367485468524362513534022455201779857030984245955 = (405322363901934232035737310979300341385476958536546218650749340171927487680960688732877567913212769 : Int) * 1209626362666782040742279351118382165678472651283580367485468524362513534022455201779857030984245955 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G027082F03LogY ^ 2) * q11EdgeS005G027082F03LogH2)) = q11EdgeS005G027082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G027082F03LogY ^ 2) 1 4 q11EdgeS005G027082F03LogH2 q11EdgeS005G027082F03LogH1 q11EdgeS005G027082F03LogH2_exact hBridge32
theorem q11EdgeS005G027082F03LogH0_exact : hsum (q11EdgeS005G027082F03LogY ^ 2) 0 6 = q11EdgeS005G027082F03LogH0 := by
  have hBridge1 : q11EdgeS005G027082F03LogY = N3.frac (-93718515129) (1005793112647) := by simp only [q11EdgeS005G027082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1005793112647 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1005793112647 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1011619785448140831346609 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-93718515129 : Int) * (-93718515129 : Int) * (1011619785448140831346609 : Int) = (8783160077984601886641 : Int) * 1005793112647 * 1005793112647 := by decide +kernel
  have hBridge6 : (q11EdgeS005G027082F03LogY * q11EdgeS005G027082F03LogY) = N3.frac (8783160077984601886641) (1011619785448140831346609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082F03LogY ^ 2) = (q11EdgeS005G027082F03LogY * q11EdgeS005G027082F03LogY) := pow_two q11EdgeS005G027082F03LogY
  have hBridge8 : (q11EdgeS005G027082F03LogY ^ 2) = N3.frac (8783160077984601886641) (1011619785448140831346609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082F03LogH0 = N3.frac (409080657559574284778641306048744356848613078887881725094949533772270248000352541824322680822251382647648836981738720978508) (407893987157795012827277447120002952531821383111465760735505769656282318624439212181002295771636071781468956944835703738865) := by simp only [q11EdgeS005G027082F03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G027082F03LogH1 = N3.frac (405322363901934232035737310979300341385476958536546218650749340171927487680960688732877567913212769) (1209626362666782040742279351118382165678472651283580367485468524362513534022455201779857030984245955) := by simp only [q11EdgeS005G027082F03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1011619785448140831346609 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1209626362666782040742279351118382165678472651283580367485468524362513534022455201779857030984245955 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (407893987157795012827277447120002952531821383111465760735505769656282318624439212181002295771636071781468956944835703738865 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (8783160077984601886641 : Int) * (405322363901934232035737310979300341385476958536546218650749340171927487680960688732877567913212769 : Int) * (407893987157795012827277447120002952531821383111465760735505769656282318624439212181002295771636071781468956944835703738865 : Int) = (1186670401779271951363858928741404316791695776415964359443764115987929375913329643320385050615310866179880036903017239643 : Int) * 1011619785448140831346609 * 1209626362666782040742279351118382165678472651283580367485468524362513534022455201779857030984245955 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G027082F03LogY ^ 2) * q11EdgeS005G027082F03LogH1) = N3.frac (1186670401779271951363858928741404316791695776415964359443764115987929375913329643320385050615310866179880036903017239643) (407893987157795012827277447120002952531821383111465760735505769656282318624439212181002295771636071781468956944835703738865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (407893987157795012827277447120002952531821383111465760735505769656282318624439212181002295771636071781468956944835703738865 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (407893987157795012827277447120002952531821383111465760735505769656282318624439212181002295771636071781468956944835703738865 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 407893987157795012827277447120002952531821383111465760735505769656282318624439212181002295771636071781468956944835703738865 + (1186670401779271951363858928741404316791695776415964359443764115987929375913329643320385050615310866179880036903017239643 : Int) * 1) * (407893987157795012827277447120002952531821383111465760735505769656282318624439212181002295771636071781468956944835703738865 : Int) = (409080657559574284778641306048744356848613078887881725094949533772270248000352541824322680822251382647648836981738720978508 : Int) * 1 * 407893987157795012827277447120002952531821383111465760735505769656282318624439212181002295771636071781468956944835703738865 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G027082F03LogY ^ 2) * q11EdgeS005G027082F03LogH1)) = N3.frac (409080657559574284778641306048744356848613078887881725094949533772270248000352541824322680822251382647648836981738720978508) (407893987157795012827277447120002952531821383111465760735505769656282318624439212181002295771636071781468956944835703738865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (407893987157795012827277447120002952531821383111465760735505769656282318624439212181002295771636071781468956944835703738865 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (407893987157795012827277447120002952531821383111465760735505769656282318624439212181002295771636071781468956944835703738865 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (409080657559574284778641306048744356848613078887881725094949533772270248000352541824322680822251382647648836981738720978508 : Int) * 407893987157795012827277447120002952531821383111465760735505769656282318624439212181002295771636071781468956944835703738865 = (409080657559574284778641306048744356848613078887881725094949533772270248000352541824322680822251382647648836981738720978508 : Int) * 407893987157795012827277447120002952531821383111465760735505769656282318624439212181002295771636071781468956944835703738865 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G027082F03LogY ^ 2) * q11EdgeS005G027082F03LogH1)) = q11EdgeS005G027082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G027082F03LogY ^ 2) 0 5 q11EdgeS005G027082F03LogH1 q11EdgeS005G027082F03LogH0 q11EdgeS005G027082F03LogH1_exact hBridge32
theorem q11EdgeS005G027082F03LogP0_exact : (q11EdgeS005G027082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G027082F03LogP0 := by
  have hBridge1 : q11EdgeS005G027082F03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G027082F03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G027082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G027082F03LogP1_exact : (q11EdgeS005G027082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G027082F03LogP1 := by
  have hBridge1 : q11EdgeS005G027082F03LogP1 = N3.frac (8783160077984601886641) (1011619785448140831346609) := by simp only [q11EdgeS005G027082F03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G027082F03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G027082F03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G027082F03LogY = N3.frac (-93718515129) (1005793112647) := by simp only [q11EdgeS005G027082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1005793112647 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1005793112647 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1011619785448140831346609 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-93718515129 : Int) * (-93718515129 : Int) * (1011619785448140831346609 : Int) = (8783160077984601886641 : Int) * 1005793112647 * 1005793112647 := by decide +kernel
  have hBridge8 : (q11EdgeS005G027082F03LogY * q11EdgeS005G027082F03LogY) = N3.frac (8783160077984601886641) (1011619785448140831346609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082F03LogY ^ 2) = (q11EdgeS005G027082F03LogY * q11EdgeS005G027082F03LogY) := pow_two q11EdgeS005G027082F03LogY
  have hBridge10 : (q11EdgeS005G027082F03LogY ^ 2) = N3.frac (8783160077984601886641) (1011619785448140831346609) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1011619785448140831346609 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1011619785448140831346609 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (8783160077984601886641 : Int) * (1011619785448140831346609 : Int) = (8783160077984601886641 : Int) * 1 * 1011619785448140831346609 := by decide +kernel
  have hBridge15 : (q11EdgeS005G027082F03LogP0 * (q11EdgeS005G027082F03LogY ^ 2)) = N3.frac (8783160077984601886641) (1011619785448140831346609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1011619785448140831346609 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1011619785448140831346609 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8783160077984601886641 : Int) * 1011619785448140831346609 = (8783160077984601886641 : Int) * 1011619785448140831346609 := by decide +kernel
  have hBridge19 : (q11EdgeS005G027082F03LogP0 * (q11EdgeS005G027082F03LogY ^ 2)) = q11EdgeS005G027082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082F03LogY ^ 2) 0 q11EdgeS005G027082F03LogP0 q11EdgeS005G027082F03LogP1 q11EdgeS005G027082F03LogP0_exact hBridge19
theorem q11EdgeS005G027082F03LogP2_exact : (q11EdgeS005G027082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G027082F03LogP2 := by
  have hBridge1 : q11EdgeS005G027082F03LogP2 = N3.frac (77143900955502477894937662537891016614262881) (1023374590310142488113985918838159851704295798881) := by simp only [q11EdgeS005G027082F03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G027082F03LogP1 = N3.frac (8783160077984601886641) (1011619785448140831346609) := by simp only [q11EdgeS005G027082F03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G027082F03LogY = N3.frac (-93718515129) (1005793112647) := by simp only [q11EdgeS005G027082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1005793112647 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1005793112647 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1011619785448140831346609 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-93718515129 : Int) * (-93718515129 : Int) * (1011619785448140831346609 : Int) = (8783160077984601886641 : Int) * 1005793112647 * 1005793112647 := by decide +kernel
  have hBridge8 : (q11EdgeS005G027082F03LogY * q11EdgeS005G027082F03LogY) = N3.frac (8783160077984601886641) (1011619785448140831346609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082F03LogY ^ 2) = (q11EdgeS005G027082F03LogY * q11EdgeS005G027082F03LogY) := pow_two q11EdgeS005G027082F03LogY
  have hBridge10 : (q11EdgeS005G027082F03LogY ^ 2) = N3.frac (8783160077984601886641) (1011619785448140831346609) := hBridge9.trans hBridge8
  have hInt11 : (1011619785448140831346609 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1011619785448140831346609 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1023374590310142488113985918838159851704295798881 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (8783160077984601886641 : Int) * (8783160077984601886641 : Int) * (1023374590310142488113985918838159851704295798881 : Int) = (77143900955502477894937662537891016614262881 : Int) * 1011619785448140831346609 * 1011619785448140831346609 := by decide +kernel
  have hBridge15 : (q11EdgeS005G027082F03LogP1 * (q11EdgeS005G027082F03LogY ^ 2)) = N3.frac (77143900955502477894937662537891016614262881) (1023374590310142488113985918838159851704295798881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1023374590310142488113985918838159851704295798881 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1023374590310142488113985918838159851704295798881 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (77143900955502477894937662537891016614262881 : Int) * 1023374590310142488113985918838159851704295798881 = (77143900955502477894937662537891016614262881 : Int) * 1023374590310142488113985918838159851704295798881 := by decide +kernel
  have hBridge19 : (q11EdgeS005G027082F03LogP1 * (q11EdgeS005G027082F03LogY ^ 2)) = q11EdgeS005G027082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082F03LogY ^ 2) 1 q11EdgeS005G027082F03LogP1 q11EdgeS005G027082F03LogP2 q11EdgeS005G027082F03LogP1_exact hBridge19
theorem q11EdgeS005G027082F03LogP3_exact : (q11EdgeS005G027082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G027082F03LogP3 := by
  have hBridge1 : q11EdgeS005G027082F03LogP3 = N3.frac (677567231132367547745025660332008897621231528289850545782136072721) (1035265983482625366825818136432704169029863655436576094204714472665344529) := by simp only [q11EdgeS005G027082F03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G027082F03LogP2 = N3.frac (77143900955502477894937662537891016614262881) (1023374590310142488113985918838159851704295798881) := by simp only [q11EdgeS005G027082F03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G027082F03LogY = N3.frac (-93718515129) (1005793112647) := by simp only [q11EdgeS005G027082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1005793112647 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1005793112647 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1011619785448140831346609 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-93718515129 : Int) * (-93718515129 : Int) * (1011619785448140831346609 : Int) = (8783160077984601886641 : Int) * 1005793112647 * 1005793112647 := by decide +kernel
  have hBridge8 : (q11EdgeS005G027082F03LogY * q11EdgeS005G027082F03LogY) = N3.frac (8783160077984601886641) (1011619785448140831346609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082F03LogY ^ 2) = (q11EdgeS005G027082F03LogY * q11EdgeS005G027082F03LogY) := pow_two q11EdgeS005G027082F03LogY
  have hBridge10 : (q11EdgeS005G027082F03LogY ^ 2) = N3.frac (8783160077984601886641) (1011619785448140831346609) := hBridge9.trans hBridge8
  have hInt11 : (1023374590310142488113985918838159851704295798881 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1011619785448140831346609 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1035265983482625366825818136432704169029863655436576094204714472665344529 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (77143900955502477894937662537891016614262881 : Int) * (8783160077984601886641 : Int) * (1035265983482625366825818136432704169029863655436576094204714472665344529 : Int) = (677567231132367547745025660332008897621231528289850545782136072721 : Int) * 1023374590310142488113985918838159851704295798881 * 1011619785448140831346609 := by decide +kernel
  have hBridge15 : (q11EdgeS005G027082F03LogP2 * (q11EdgeS005G027082F03LogY ^ 2)) = N3.frac (677567231132367547745025660332008897621231528289850545782136072721) (1035265983482625366825818136432704169029863655436576094204714472665344529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1035265983482625366825818136432704169029863655436576094204714472665344529 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1035265983482625366825818136432704169029863655436576094204714472665344529 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (677567231132367547745025660332008897621231528289850545782136072721 : Int) * 1035265983482625366825818136432704169029863655436576094204714472665344529 = (677567231132367547745025660332008897621231528289850545782136072721 : Int) * 1035265983482625366825818136432704169029863655436576094204714472665344529 := by decide +kernel
  have hBridge19 : (q11EdgeS005G027082F03LogP2 * (q11EdgeS005G027082F03LogY ^ 2)) = q11EdgeS005G027082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082F03LogY ^ 2) 2 q11EdgeS005G027082F03LogP2 q11EdgeS005G027082F03LogP3 q11EdgeS005G027082F03LogP2_exact hBridge19
theorem q11EdgeS005G027082F03LogP4_exact : (q11EdgeS005G027082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G027082F03LogP4 := by
  have hBridge1 : q11EdgeS005G027082F03LogP4 = N3.frac (5951181454632376121943548353479458025181433821888574577782376905373670681673078974420161) (1047295552092451983326648788847084126128547750029073911242829891222955440712082425783426000852161) := by simp only [q11EdgeS005G027082F03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G027082F03LogP3 = N3.frac (677567231132367547745025660332008897621231528289850545782136072721) (1035265983482625366825818136432704169029863655436576094204714472665344529) := by simp only [q11EdgeS005G027082F03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G027082F03LogY = N3.frac (-93718515129) (1005793112647) := by simp only [q11EdgeS005G027082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1005793112647 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1005793112647 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1011619785448140831346609 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-93718515129 : Int) * (-93718515129 : Int) * (1011619785448140831346609 : Int) = (8783160077984601886641 : Int) * 1005793112647 * 1005793112647 := by decide +kernel
  have hBridge8 : (q11EdgeS005G027082F03LogY * q11EdgeS005G027082F03LogY) = N3.frac (8783160077984601886641) (1011619785448140831346609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082F03LogY ^ 2) = (q11EdgeS005G027082F03LogY * q11EdgeS005G027082F03LogY) := pow_two q11EdgeS005G027082F03LogY
  have hBridge10 : (q11EdgeS005G027082F03LogY ^ 2) = N3.frac (8783160077984601886641) (1011619785448140831346609) := hBridge9.trans hBridge8
  have hInt11 : (1035265983482625366825818136432704169029863655436576094204714472665344529 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1011619785448140831346609 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1047295552092451983326648788847084126128547750029073911242829891222955440712082425783426000852161 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (677567231132367547745025660332008897621231528289850545782136072721 : Int) * (8783160077984601886641 : Int) * (1047295552092451983326648788847084126128547750029073911242829891222955440712082425783426000852161 : Int) = (5951181454632376121943548353479458025181433821888574577782376905373670681673078974420161 : Int) * 1035265983482625366825818136432704169029863655436576094204714472665344529 * 1011619785448140831346609 := by decide +kernel
  have hBridge15 : (q11EdgeS005G027082F03LogP3 * (q11EdgeS005G027082F03LogY ^ 2)) = N3.frac (5951181454632376121943548353479458025181433821888574577782376905373670681673078974420161) (1047295552092451983326648788847084126128547750029073911242829891222955440712082425783426000852161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1047295552092451983326648788847084126128547750029073911242829891222955440712082425783426000852161 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1047295552092451983326648788847084126128547750029073911242829891222955440712082425783426000852161 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5951181454632376121943548353479458025181433821888574577782376905373670681673078974420161 : Int) * 1047295552092451983326648788847084126128547750029073911242829891222955440712082425783426000852161 = (5951181454632376121943548353479458025181433821888574577782376905373670681673078974420161 : Int) * 1047295552092451983326648788847084126128547750029073911242829891222955440712082425783426000852161 := by decide +kernel
  have hBridge19 : (q11EdgeS005G027082F03LogP3 * (q11EdgeS005G027082F03LogY ^ 2)) = q11EdgeS005G027082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082F03LogY ^ 2) 3 q11EdgeS005G027082F03LogP3 q11EdgeS005G027082F03LogP4 q11EdgeS005G027082F03LogP3_exact hBridge19
theorem q11EdgeS005G027082F03LogP5_exact : (q11EdgeS005G027082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G027082F03LogP5 := by
  have hBridge1 : q11EdgeS005G027082F03LogP5 = N3.frac (52270179369169417153876625824746196554904713754461064801372281720411589401168626098058004419705876899626969201) (1059464901708558474876045317194812863719016579510300677235079921185148879543997953716889079926327459172646641415157672049) := by simp only [q11EdgeS005G027082F03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G027082F03LogP4 = N3.frac (5951181454632376121943548353479458025181433821888574577782376905373670681673078974420161) (1047295552092451983326648788847084126128547750029073911242829891222955440712082425783426000852161) := by simp only [q11EdgeS005G027082F03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G027082F03LogY = N3.frac (-93718515129) (1005793112647) := by simp only [q11EdgeS005G027082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1005793112647 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1005793112647 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1011619785448140831346609 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-93718515129 : Int) * (-93718515129 : Int) * (1011619785448140831346609 : Int) = (8783160077984601886641 : Int) * 1005793112647 * 1005793112647 := by decide +kernel
  have hBridge8 : (q11EdgeS005G027082F03LogY * q11EdgeS005G027082F03LogY) = N3.frac (8783160077984601886641) (1011619785448140831346609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082F03LogY ^ 2) = (q11EdgeS005G027082F03LogY * q11EdgeS005G027082F03LogY) := pow_two q11EdgeS005G027082F03LogY
  have hBridge10 : (q11EdgeS005G027082F03LogY ^ 2) = N3.frac (8783160077984601886641) (1011619785448140831346609) := hBridge9.trans hBridge8
  have hInt11 : (1047295552092451983326648788847084126128547750029073911242829891222955440712082425783426000852161 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1011619785448140831346609 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1059464901708558474876045317194812863719016579510300677235079921185148879543997953716889079926327459172646641415157672049 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5951181454632376121943548353479458025181433821888574577782376905373670681673078974420161 : Int) * (8783160077984601886641 : Int) * (1059464901708558474876045317194812863719016579510300677235079921185148879543997953716889079926327459172646641415157672049 : Int) = (52270179369169417153876625824746196554904713754461064801372281720411589401168626098058004419705876899626969201 : Int) * 1047295552092451983326648788847084126128547750029073911242829891222955440712082425783426000852161 * 1011619785448140831346609 := by decide +kernel
  have hBridge15 : (q11EdgeS005G027082F03LogP4 * (q11EdgeS005G027082F03LogY ^ 2)) = N3.frac (52270179369169417153876625824746196554904713754461064801372281720411589401168626098058004419705876899626969201) (1059464901708558474876045317194812863719016579510300677235079921185148879543997953716889079926327459172646641415157672049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1059464901708558474876045317194812863719016579510300677235079921185148879543997953716889079926327459172646641415157672049 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1059464901708558474876045317194812863719016579510300677235079921185148879543997953716889079926327459172646641415157672049 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (52270179369169417153876625824746196554904713754461064801372281720411589401168626098058004419705876899626969201 : Int) * 1059464901708558474876045317194812863719016579510300677235079921185148879543997953716889079926327459172646641415157672049 = (52270179369169417153876625824746196554904713754461064801372281720411589401168626098058004419705876899626969201 : Int) * 1059464901708558474876045317194812863719016579510300677235079921185148879543997953716889079926327459172646641415157672049 := by decide +kernel
  have hBridge19 : (q11EdgeS005G027082F03LogP4 * (q11EdgeS005G027082F03LogY ^ 2)) = q11EdgeS005G027082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082F03LogY ^ 2) 4 q11EdgeS005G027082F03LogP4 q11EdgeS005G027082F03LogP5 q11EdgeS005G027082F03LogP4_exact hBridge19
theorem q11EdgeS005G027082F03LogP6_exact : (q11EdgeS005G027082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G027082F03LogP6 := by
  have hBridge1 : q11EdgeS005G027082F03LogP6 = N3.frac (459097352704383186617235829086243266632630348140243400718949386454724854544180822092835420315776031484974054872419802141429400343841) (1071775656556247538848259650290218707170319069559752508715214280490614560384391048119148693934770997840696086705306772588829544347330718270231841) := by simp only [q11EdgeS005G027082F03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G027082F03LogP5 = N3.frac (52270179369169417153876625824746196554904713754461064801372281720411589401168626098058004419705876899626969201) (1059464901708558474876045317194812863719016579510300677235079921185148879543997953716889079926327459172646641415157672049) := by simp only [q11EdgeS005G027082F03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G027082F03LogY = N3.frac (-93718515129) (1005793112647) := by simp only [q11EdgeS005G027082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1005793112647 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1005793112647 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1011619785448140831346609 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-93718515129 : Int) * (-93718515129 : Int) * (1011619785448140831346609 : Int) = (8783160077984601886641 : Int) * 1005793112647 * 1005793112647 := by decide +kernel
  have hBridge8 : (q11EdgeS005G027082F03LogY * q11EdgeS005G027082F03LogY) = N3.frac (8783160077984601886641) (1011619785448140831346609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082F03LogY ^ 2) = (q11EdgeS005G027082F03LogY * q11EdgeS005G027082F03LogY) := pow_two q11EdgeS005G027082F03LogY
  have hBridge10 : (q11EdgeS005G027082F03LogY ^ 2) = N3.frac (8783160077984601886641) (1011619785448140831346609) := hBridge9.trans hBridge8
  have hInt11 : (1059464901708558474876045317194812863719016579510300677235079921185148879543997953716889079926327459172646641415157672049 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1011619785448140831346609 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1071775656556247538848259650290218707170319069559752508715214280490614560384391048119148693934770997840696086705306772588829544347330718270231841 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (52270179369169417153876625824746196554904713754461064801372281720411589401168626098058004419705876899626969201 : Int) * (8783160077984601886641 : Int) * (1071775656556247538848259650290218707170319069559752508715214280490614560384391048119148693934770997840696086705306772588829544347330718270231841 : Int) = (459097352704383186617235829086243266632630348140243400718949386454724854544180822092835420315776031484974054872419802141429400343841 : Int) * 1059464901708558474876045317194812863719016579510300677235079921185148879543997953716889079926327459172646641415157672049 * 1011619785448140831346609 := by decide +kernel
  have hBridge15 : (q11EdgeS005G027082F03LogP5 * (q11EdgeS005G027082F03LogY ^ 2)) = N3.frac (459097352704383186617235829086243266632630348140243400718949386454724854544180822092835420315776031484974054872419802141429400343841) (1071775656556247538848259650290218707170319069559752508715214280490614560384391048119148693934770997840696086705306772588829544347330718270231841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1071775656556247538848259650290218707170319069559752508715214280490614560384391048119148693934770997840696086705306772588829544347330718270231841 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1071775656556247538848259650290218707170319069559752508715214280490614560384391048119148693934770997840696086705306772588829544347330718270231841 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (459097352704383186617235829086243266632630348140243400718949386454724854544180822092835420315776031484974054872419802141429400343841 : Int) * 1071775656556247538848259650290218707170319069559752508715214280490614560384391048119148693934770997840696086705306772588829544347330718270231841 = (459097352704383186617235829086243266632630348140243400718949386454724854544180822092835420315776031484974054872419802141429400343841 : Int) * 1071775656556247538848259650290218707170319069559752508715214280490614560384391048119148693934770997840696086705306772588829544347330718270231841 := by decide +kernel
  have hBridge19 : (q11EdgeS005G027082F03LogP5 * (q11EdgeS005G027082F03LogY ^ 2)) = q11EdgeS005G027082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082F03LogY ^ 2) 5 q11EdgeS005G027082F03LogP5 q11EdgeS005G027082F03LogP6 q11EdgeS005G027082F03LogP5_exact hBridge19
def q11EdgeS005G027082F03LogPositive : QI := ⟨((355374406525 : Rat) / 137438953472), ((1421497626101 : Rat) / 549755813888)⟩
theorem q11EdgeS005G027082F03LogPositive_exact : logPos q11EdgeS005G027082F03LogArgument q11EdgeS005G027082F03LogK = q11EdgeS005G027082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G027082F03LogArgument q11EdgeS005G027082F03LogK q11EdgeS005G027082F03LogDown q11EdgeS005G027082F03LogUp q11EdgeS005G027082F03LogY q11EdgeS005G027082F03LogH0 q11EdgeS005G027082F03LogP6 q11EdgeS005G027082F03LogPositive
    q11EdgeS005G027082F03LogDown_exact q11EdgeS005G027082F03LogUp_exact q11EdgeS005G027082F03LogY_exact q11EdgeS005G027082F03LogH0_exact q11EdgeS005G027082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G027082F03LogDown = N3.frac (456037298759) (549755813888) := by simp only [q11EdgeS005G027082F03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G027082F03LogUp = N3.frac (912074597519) (1099511627776) := by simp only [q11EdgeS005G027082F03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G027082F03LogY = N3.frac (-93718515129) (1005793112647) := by simp only [q11EdgeS005G027082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G027082F03LogH0 = N3.frac (409080657559574284778641306048744356848613078887881725094949533772270248000352541824322680822251382647648836981738720978508) (407893987157795012827277447120002952531821383111465760735505769656282318624439212181002295771636071781468956944835703738865) := by simp only [q11EdgeS005G027082F03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G027082F03LogP6 = N3.frac (459097352704383186617235829086243266632630348140243400718949386454724854544180822092835420315776031484974054872419802141429400343841) (1071775656556247538848259650290218707170319069559752508715214280490614560384391048119148693934770997840696086705306772588829544347330718270231841) := by simp only [q11EdgeS005G027082F03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (456037298759 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G027082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1005793112647 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-93718515129 : Int) * 1 < (0 : Int) * 1005793112647 := by decide +kernel
  have hBridge16 : q11EdgeS005G027082F03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G027082F03LogY) = N3.frac (93718515129) (1005793112647) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-93718515129) (1005793112647))
  have hInt18 : (1005793112647 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (407893987157795012827277447120002952531821383111465760735505769656282318624439212181002295771636071781468956944835703738865 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (410256962973434090700720675325491715362810818235913825244730104152419596567464934624370776624406771332787584579550729935531764016925655 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-93718515129 : Int) * (409080657559574284778641306048744356848613078887881725094949533772270248000352541824322680822251382647648836981738720978508 : Int) * (410256962973434090700720675325491715362810818235913825244730104152419596567464934624370776624406771332787584579550729935531764016925655 : Int) = (-38338431794478230826826449656993567218770119596421213948073646842328005677897621688296390422818004364504845604952335018749411681847532 : Int) * 1005793112647 * 407893987157795012827277447120002952531821383111465760735505769656282318624439212181002295771636071781468956944835703738865 := by decide +kernel
  have hBridge22 : (q11EdgeS005G027082F03LogY * q11EdgeS005G027082F03LogH0) = N3.frac (-38338431794478230826826449656993567218770119596421213948073646842328005677897621688296390422818004364504845604952335018749411681847532) (410256962973434090700720675325491715362810818235913825244730104152419596567464934624370776624406771332787584579550729935531764016925655) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (410256962973434090700720675325491715362810818235913825244730104152419596567464934624370776624406771332787584579550729935531764016925655 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (410256962973434090700720675325491715362810818235913825244730104152419596567464934624370776624406771332787584579550729935531764016925655 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-38338431794478230826826449656993567218770119596421213948073646842328005677897621688296390422818004364504845604952335018749411681847532 : Int) * (410256962973434090700720675325491715362810818235913825244730104152419596567464934624370776624406771332787584579550729935531764016925655 : Int) = (-76676863588956461653652899313987134437540239192842427896147293684656011355795243376592780845636008729009691209904670037498823363695064 : Int) * 1 * 410256962973434090700720675325491715362810818235913825244730104152419596567464934624370776624406771332787584579550729935531764016925655 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G027082F03LogY * q11EdgeS005G027082F03LogH0)) = N3.frac (-76676863588956461653652899313987134437540239192842427896147293684656011355795243376592780845636008729009691209904670037498823363695064) (410256962973434090700720675325491715362810818235913825244730104152419596567464934624370776624406771332787584579550729935531764016925655) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1005793112647 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1071775656556247538848259650290218707170319069559752508715214280490614560384391048119148693934770997840696086705306772588829544347330718270231841 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1077984573666990264932424127084254770383223434544644383695642366060239744958956209081401319796478051901335832896482693815128645711616487214934715041719193127 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (93718515129 : Int) * (459097352704383186617235829086243266632630348140243400718949386454724854544180822092835420315776031484974054872419802141429400343841 : Int) * (1077984573666990264932424127084254770383223434544644383695642366060239744958956209081401319796478051901335832896482693815128645711616487214934715041719193127 : Int) = (43025922195109584739600646380379947829684548167245938164021267551442398954131134774219053781371129964100121297733351391830737853809660560470489 : Int) * 1005793112647 * 1071775656556247538848259650290218707170319069559752508715214280490614560384391048119148693934770997840696086705306772588829544347330718270231841 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G027082F03LogY) * q11EdgeS005G027082F03LogP6) = N3.frac (43025922195109584739600646380379947829684548167245938164021267551442398954131134774219053781371129964100121297733351391830737853809660560470489) (1077984573666990264932424127084254770383223434544644383695642366060239744958956209081401319796478051901335832896482693815128645711616487214934715041719193127) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1005793112647 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1005793112647 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (1011619785448140831346609 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-93718515129 : Int) * (-93718515129 : Int) * (1011619785448140831346609 : Int) = (8783160077984601886641 : Int) * 1005793112647 * 1005793112647 := by decide +kernel
  have hBridge37 : (q11EdgeS005G027082F03LogY * q11EdgeS005G027082F03LogY) = N3.frac (8783160077984601886641) (1011619785448140831346609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G027082F03LogY ^ 2) = (q11EdgeS005G027082F03LogY * q11EdgeS005G027082F03LogY) := pow_two q11EdgeS005G027082F03LogY
  have hBridge39 : (q11EdgeS005G027082F03LogY ^ 2) = N3.frac (8783160077984601886641) (1011619785448140831346609) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1011619785448140831346609 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1011619785448140831346609 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 1011619785448140831346609 - (8783160077984601886641 : Int) * 1) * (1011619785448140831346609 : Int) = (1002836625370156229459968 : Int) * 1 * 1011619785448140831346609 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G027082F03LogY ^ 2)) = N3.frac (1002836625370156229459968) (1011619785448140831346609) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1077984573666990264932424127084254770383223434544644383695642366060239744958956209081401319796478051901335832896482693815128645711616487214934715041719193127 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (1011619785448140831346609 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (1068625216319189035590126420908893903615969610365577836233445706618187173120994845408945282241250151721854000993879969317454104462469630548893875479200661504 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (1002836625370156229459968 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (43025922195109584739600646380379947829684548167245938164021267551442398954131134774219053781371129964100121297733351391830737853809660560470489 : Int) * 1011619785448140831346609 * (1068625216319189035590126420908893903615969610365577836233445706618187173120994845408945282241250151721854000993879969317454104462469630548893875479200661504 : Int) = (43025922195109584739600646380379947829684548167245938164021267551442398954131134774219053781371129964100121297733351391830737853809660560470489 : Int) * 1077984573666990264932424127084254770383223434544644383695642366060239744958956209081401319796478051901335832896482693815128645711616487214934715041719193127 * (1002836625370156229459968 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G027082F03LogY) * q11EdgeS005G027082F03LogP6) / ((1 : Rat) - (q11EdgeS005G027082F03LogY ^ 2))) = N3.frac (43025922195109584739600646380379947829684548167245938164021267551442398954131134774219053781371129964100121297733351391830737853809660560470489) (1068625216319189035590126420908893903615969610365577836233445706618187173120994845408945282241250151721854000993879969317454104462469630548893875479200661504) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (1068625216319189035590126420908893903615969610365577836233445706618187173120994845408945282241250151721854000993879969317454104462469630548893875479200661504 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (534312608159594517795063210454446951807984805182788918116722853309093586560497422704472641120625075860927000496939984658727052231234815274446937739600330752 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (43025922195109584739600646380379947829684548167245938164021267551442398954131134774219053781371129964100121297733351391830737853809660560470489 : Int) * (534312608159594517795063210454446951807984805182788918116722853309093586560497422704472641120625075860927000496939984658727052231234815274446937739600330752 : Int) = (43025922195109584739600646380379947829684548167245938164021267551442398954131134774219053781371129964100121297733351391830737853809660560470489 : Int) * 1 * 1068625216319189035590126420908893903615969610365577836233445706618187173120994845408945282241250151721854000993879969317454104462469630548893875479200661504 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G027082F03LogY) * q11EdgeS005G027082F03LogP6) / ((1 : Rat) - (q11EdgeS005G027082F03LogY ^ 2)))) = N3.frac (43025922195109584739600646380379947829684548167245938164021267551442398954131134774219053781371129964100121297733351391830737853809660560470489) (534312608159594517795063210454446951807984805182788918116722853309093586560497422704472641120625075860927000496939984658727052231234815274446937739600330752) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS005G027082F03LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS005G027082F03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS005G027082F03LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G027082F03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((912074597519 : Int) * 549755813888 - (456037298759 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge71 : (q11EdgeS005G027082F03LogUp - q11EdgeS005G027082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (912074597518 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (456037298759 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 549755813888 * (912074597518 : Int) = (1 : Int) * 1099511627776 * (456037298759 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G027082F03LogUp - q11EdgeS005G027082F03LogDown) / q11EdgeS005G027082F03LogDown) = N3.frac (1) (912074597518) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (410256962973434090700720675325491715362810818235913825244730104152419596567464934624370776624406771332787584579550729935531764016925655 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (534312608159594517795063210454446951807984805182788918116722853309093586560497422704472641120625075860927000496939984658727052231234815274446937739600330752 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (29387193448777698478728476574994582349439164285053390496419756932000147260827358248745995261634379172350985027331699156229987872717914840094581575678018191360 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-76676863588956461653652899313987134437540239192842427896147293684656011355795243376592780845636008729009691209904670037498823363695064 : Int) * 534312608159594517795063210454446951807984805182788918116722853309093586560497422704472641120625075860927000496939984658727052231234815274446937739600330752 - (43025922195109584739600646380379947829684548167245938164021267551442398954131134774219053781371129964100121297733351391830737853809660560470489 : Int) * 410256962973434090700720675325491715362810818235913825244730104152419596567464934624370776624406771332787584579550729935531764016925655) * (29387193448777698478728476574994582349439164285053390496419756932000147260827358248745995261634379172350985027331699156229987872717914840094581575678018191360 : Int) = (-5492454794682145282120418595138396623526185768803117634186717679734726915958917815229770723721260483969354172360866916522934850078435678222653758552664962463 : Int) * 410256962973434090700720675325491715362810818235913825244730104152419596567464934624370776624406771332787584579550729935531764016925655 * 534312608159594517795063210454446951807984805182788918116722853309093586560497422704472641120625075860927000496939984658727052231234815274446937739600330752 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G027082F03LogY * q11EdgeS005G027082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G027082F03LogY) * q11EdgeS005G027082F03LogP6) / ((1 : Rat) - (q11EdgeS005G027082F03LogY ^ 2))))) = N3.frac (-5492454794682145282120418595138396623526185768803117634186717679734726915958917815229770723721260483969354172360866916522934850078435678222653758552664962463) (29387193448777698478728476574994582349439164285053390496419756932000147260827358248745995261634379172350985027331699156229987872717914840094581575678018191360) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G027082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (29387193448777698478728476574994582349439164285053390496419756932000147260827358248745995261634379172350985027331699156229987872717914840094581575678018191360 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (2802581162336129997132156045436342463439861706261958169595695203018202520449386429667090917743146817431543829663438716528891360542098506936510236327936000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-5492454794682145282120418595138396623526185768803117634186717679734726915958917815229770723721260483969354172360866916522934850078435678222653758552664962463 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 29387193448777698478728476574994582349439164285053390496419756932000147260827358248745995261634379172350985027331699156229987872717914840094581575678018191360) * (2802581162336129997132156045436342463439861706261958169595695203018202520449386429667090917743146817431543829663438716528891360542098506936510236327936000000000000000000000 : Int) = (7246603616683739072976643596645241212243790696066320047568356141529220630812923992086075816718178009944518666692255458096482963110569408393568859374551854954646935473033873 : Int) * 29387193448777698478728476574994582349439164285053390496419756932000147260827358248745995261634379172350985027331699156229987872717914840094581575678018191360 * 250000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G027082F03LogY * q11EdgeS005G027082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G027082F03LogY) * q11EdgeS005G027082F03LogP6) / ((1 : Rat) - (q11EdgeS005G027082F03LogY ^ 2))))) + ((q11EdgeS005G027082F03LogK : Rat) * L2.lo)) = N3.frac (7246603616683739072976643596645241212243790696066320047568356141529220630812923992086075816718178009944518666692255458096482963110569408393568859374551854954646935473033873) (2802581162336129997132156045436342463439861706261958169595695203018202520449386429667090917743146817431543829663438716528891360542098506936510236327936000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (410256962973434090700720675325491715362810818235913825244730104152419596567464934624370776624406771332787584579550729935531764016925655 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (534312608159594517795063210454446951807984805182788918116722853309093586560497422704472641120625075860927000496939984658727052231234815274446937739600330752 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (29387193448777698478728476574994582349439164285053390496419756932000147260827358248745995261634379172350985027331699156229987872717914840094581575678018191360 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-76676863588956461653652899313987134437540239192842427896147293684656011355795243376592780845636008729009691209904670037498823363695064 : Int) * 534312608159594517795063210454446951807984805182788918116722853309093586560497422704472641120625075860927000496939984658727052231234815274446937739600330752 + (43025922195109584739600646380379947829684548167245938164021267551442398954131134774219053781371129964100121297733351391830737853809660560470489 : Int) * 410256962973434090700720675325491715362810818235913825244730104152419596567464934624370776624406771332787584579550729935531764016925655) * (29387193448777698478728476574994582349439164285053390496419756932000147260827358248745995261634379172350985027331699156229987872717914840094581575678018191360 : Int) = (-5492454794677412430678956540817040552424343974541852333888320626536684576528259151344816298896096388053403348064815903180184181425334297058734695891013208673 : Int) * 410256962973434090700720675325491715362810818235913825244730104152419596567464934624370776624406771332787584579550729935531764016925655 * 534312608159594517795063210454446951807984805182788918116722853309093586560497422704472641120625075860927000496939984658727052231234815274446937739600330752 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G027082F03LogY * q11EdgeS005G027082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G027082F03LogY) * q11EdgeS005G027082F03LogP6) / ((1 : Rat) - (q11EdgeS005G027082F03LogY ^ 2))))) = N3.frac (-5492454794677412430678956540817040552424343974541852333888320626536684576528259151344816298896096388053403348064815903180184181425334297058734695891013208673) (29387193448777698478728476574994582349439164285053390496419756932000147260827358248745995261634379172350985027331699156229987872717914840094581575678018191360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (29387193448777698478728476574994582349439164285053390496419756932000147260827358248745995261634379172350985027331699156229987872717914840094581575678018191360 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (912074597518 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (29387193448777698478728476574994582349439164285053390496419756932000147260827358248745995261634379172350985027331699156229987872717914840094581575678018191360 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-5492454794677412430678956540817040552424343974541852333888320626536684576528259151344816298896096388053403348064815903180184181425334297058734695891013208673 : Int) * 912074597518 + (1 : Int) * 29387193448777698478728476574994582349439164285053390496419756932000147260827358248745995261634379172350985027331699156229987872717914840094581575678018191360) * (29387193448777698478728476574994582349439164285053390496419756932000147260827358248745995261634379172350985027331699156229987872717914840094581575678018191360 : Int) = (-5492454794645192266310002349523397708554099017785697577518798335481134862358086516528326685148193292644398578084925196742990960022892475530563079366425709153 : Int) * 29387193448777698478728476574994582349439164285053390496419756932000147260827358248745995261634379172350985027331699156229987872717914840094581575678018191360 * 912074597518 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G027082F03LogY * q11EdgeS005G027082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G027082F03LogY) * q11EdgeS005G027082F03LogP6) / ((1 : Rat) - (q11EdgeS005G027082F03LogY ^ 2))))) + ((q11EdgeS005G027082F03LogUp - q11EdgeS005G027082F03LogDown) / q11EdgeS005G027082F03LogDown)) = N3.frac (-5492454794645192266310002349523397708554099017785697577518798335481134862358086516528326685148193292644398578084925196742990960022892475530563079366425709153) (29387193448777698478728476574994582349439164285053390496419756932000147260827358248745995261634379172350985027331699156229987872717914840094581575678018191360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G027082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (29387193448777698478728476574994582349439164285053390496419756932000147260827358248745995261634379172350985027331699156229987872717914840094581575678018191360 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (2802581162336129997132156045436342463439861706261958169595695203018202520449386429667090917743146817431543829663438716528891360542098506936510236327936000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-5492454794645192266310002349523397708554099017785697577518798335481134862358086516528326685148193292644398578084925196742990960022892475530563079366425709153 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 29387193448777698478728476574994582349439164285053390496419756932000147260827358248745995261634379172350985027331699156229987872717914840094581575678018191360) * (2802581162336129997132156045436342463439861706261958169595695203018202520449386429667090917743146817431543829663438716528891360542098506936510236327936000000000000000000000 : Int) = (7246603616687263187197068727433101101168103350305726479344944200133823980077689762657731531479566466701104701020952589870369436781993320376773761134377648475610444680064367 : Int) * 29387193448777698478728476574994582349439164285053390496419756932000147260827358248745995261634379172350985027331699156229987872717914840094581575678018191360 * 125000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G027082F03LogY * q11EdgeS005G027082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G027082F03LogY) * q11EdgeS005G027082F03LogP6) / ((1 : Rat) - (q11EdgeS005G027082F03LogY ^ 2))))) + ((q11EdgeS005G027082F03LogUp - q11EdgeS005G027082F03LogDown) / q11EdgeS005G027082F03LogDown)) + ((q11EdgeS005G027082F03LogK : Rat) * L2.hi)) = N3.frac (7246603616687263187197068727433101101168103350305726479344944200133823980077689762657731531479566466701104701020952589870369436781993320376773761134377648475610444680064367) (2802581162336129997132156045436342463439861706261958169595695203018202520449386429667090917743146817431543829663438716528891360542098506936510236327936000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2802581162336129997132156045436342463439861706261958169595695203018202520449386429667090917743146817431543829663438716528891360542098506936510236327936000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (2842995252200 : Int) * 2802581162336129997132156045436342463439861706261958169595695203018202520449386429667090917743146817431543829663438716528891360542098506936510236327936000000000000000000000 ≤ (7246603616683739072976643596645241212243790696066320047568356141529220630812923992086075816718178009944518666692255458096482963110569408393568859374551854954646935473033873 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (7246603616683739072976643596645241212243790696066320047568356141529220630812923992086075816718178009944518666692255458096482963110569408393568859374551854954646935473033873 : Int) * 1099511627776 < ((2842995252200 : Int)+1) * 2802581162336129997132156045436342463439861706261958169595695203018202520449386429667090917743146817431543829663438716528891360542098506936510236327936000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G027082F03LogY * q11EdgeS005G027082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G027082F03LogY) * q11EdgeS005G027082F03LogP6) / ((1 : Rat) - (q11EdgeS005G027082F03LogY ^ 2))))) + ((q11EdgeS005G027082F03LogK : Rat) * L2.lo))) = N3.frac (2842995252200) 1099511627776 := root129_rdn_cert (2842995252200 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2802581162336129997132156045436342463439861706261958169595695203018202520449386429667090917743146817431543829663438716528891360542098506936510236327936000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((2842995252202 : Int)-1) * 2802581162336129997132156045436342463439861706261958169595695203018202520449386429667090917743146817431543829663438716528891360542098506936510236327936000000000000000000000 < (7246603616687263187197068727433101101168103350305726479344944200133823980077689762657731531479566466701104701020952589870369436781993320376773761134377648475610444680064367 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (7246603616687263187197068727433101101168103350305726479344944200133823980077689762657731531479566466701104701020952589870369436781993320376773761134377648475610444680064367 : Int) * 1099511627776 ≤ (2842995252202 : Int) * 2802581162336129997132156045436342463439861706261958169595695203018202520449386429667090917743146817431543829663438716528891360542098506936510236327936000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G027082F03LogY * q11EdgeS005G027082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G027082F03LogY) * q11EdgeS005G027082F03LogP6) / ((1 : Rat) - (q11EdgeS005G027082F03LogY ^ 2))))) + ((q11EdgeS005G027082F03LogUp - q11EdgeS005G027082F03LogDown) / q11EdgeS005G027082F03LogDown)) + ((q11EdgeS005G027082F03LogK : Rat) * L2.hi))) = N3.frac (2842995252202) 1099511627776 := root129_rup_cert (2842995252202 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G027082F03LogPositive.lo = N3.frac (355374406525) (137438953472) := by simp only [q11EdgeS005G027082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G027082F03LogPositive.hi = N3.frac (1421497626101) (549755813888) := by simp only [q11EdgeS005G027082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (2842995252200 : Int) * 137438953472 = (355374406525 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G027082F03LogY * q11EdgeS005G027082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G027082F03LogY) * q11EdgeS005G027082F03LogP6) / ((1 : Rat) - (q11EdgeS005G027082F03LogY ^ 2))))) + ((q11EdgeS005G027082F03LogK : Rat) * L2.lo))) = q11EdgeS005G027082F03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (2842995252202 : Int) * 549755813888 = (1421497626101 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G027082F03LogY * q11EdgeS005G027082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G027082F03LogY) * q11EdgeS005G027082F03LogP6) / ((1 : Rat) - (q11EdgeS005G027082F03LogY ^ 2))))) + ((q11EdgeS005G027082F03LogUp - q11EdgeS005G027082F03LogDown) / q11EdgeS005G027082F03LogDown)) + ((q11EdgeS005G027082F03LogK : Rat) * L2.hi))) = q11EdgeS005G027082F03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G027082F03LogValue : QI := ⟨((355374406525 : Rat) / 137438953472), ((1421497626101 : Rat) / 549755813888)⟩
theorem q11EdgeS005G027082F03LogValue_exact : logI q11EdgeS005G027082F03LogArgument = q11EdgeS005G027082F03LogValue := by
  refine q11LogI082_exact q11EdgeS005G027082F03LogArgument q11EdgeS005G027082F03LogK q11EdgeS005G027082F03LogPositive q11EdgeS005G027082F03LogValue q11EdgeS005G027082F03LogK_exact q11EdgeS005G027082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G027082F03LogArgument = N3.frac (2492921188765303688421264459895964502744685321) (187827004613660638359783856482271908025000000) := by simp only [q11EdgeS005G027082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (187827004613660638359783856482271908025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 187827004613660638359783856482271908025000000 < (2492921188765303688421264459895964502744685321 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G027082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G027082F03LogPositive.lo = N3.frac (355374406525) (137438953472) := by simp only [q11EdgeS005G027082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G027082F03LogPositive.hi = N3.frac (1421497626101) (549755813888) := by simp only [q11EdgeS005G027082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G027082F03LogValue.lo = N3.frac (355374406525) (137438953472) := by simp only [q11EdgeS005G027082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G027082F03LogValue.hi = N3.frac (1421497626101) (549755813888) := by simp only [q11EdgeS005G027082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (355374406525 : Int) * 137438953472 = (355374406525 : Int) * 137438953472 := by decide +kernel
  have hBridge16 : q11EdgeS005G027082F03LogPositive.lo = q11EdgeS005G027082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1421497626101 : Int) * 549755813888 = (1421497626101 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G027082F03LogPositive.hi = q11EdgeS005G027082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G027082F03AtanMagnitude : Rat := ((49104756508567623252861 : Rat) / 9035711206075000000000)
def q11EdgeS005G027082F03AtanReduced : Rat := ((9035711206075000000000 : Rat) / 49104756508567623252861)
def q11EdgeS005G027082F03AtanRatio : Rat := ((-12961911684267623252861 : Rat) / 205454737240345493011444)
def q11EdgeS005G027082F03AtanDown : Rat := ((-69366970101 : Rat) / 1099511627776)
def q11EdgeS005G027082F03AtanUp : Rat := ((-17341742525 : Rat) / 274877906944)
def q11EdgeS005G027082F03AtanIndex : Nat := 1
theorem q11EdgeS005G027082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G027082F03AtanArgument = q11EdgeS005G027082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS005G027082F03AtanArgument = N3.frac (49104756508567623252861) (9035711206075000000000) := by simp only [q11EdgeS005G027082F03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (9035711206075000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 9035711206075000000000 ≤ (49104756508567623252861 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G027082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G027082F03AtanMagnitude = N3.frac (49104756508567623252861) (9035711206075000000000) := by simp only [q11EdgeS005G027082F03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (9035711206075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (9035711206075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (49104756508567623252861 : Int) * 9035711206075000000000 = (49104756508567623252861 : Int) * 9035711206075000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G027082F03AtanArgument = q11EdgeS005G027082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G027082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS005G027082F03AtanMagnitude = q11EdgeS005G027082F03AtanReduced := by
  have hBridge1 : q11EdgeS005G027082F03AtanMagnitude = N3.frac (49104756508567623252861) (9035711206075000000000) := by simp only [q11EdgeS005G027082F03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (9035711206075000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 9035711206075000000000 < (49104756508567623252861 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G027082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (9035711206075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (49104756508567623252861 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (49104756508567623252861 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 9035711206075000000000 * (49104756508567623252861 : Int) = (9035711206075000000000 : Int) * 1 * (49104756508567623252861 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G027082F03AtanMagnitude) = N3.frac (9035711206075000000000) (49104756508567623252861) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G027082F03AtanReduced = N3.frac (9035711206075000000000) (49104756508567623252861) := by simp only [q11EdgeS005G027082F03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (49104756508567623252861 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (49104756508567623252861 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9035711206075000000000 : Int) * 49104756508567623252861 = (9035711206075000000000 : Int) * 49104756508567623252861 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G027082F03AtanMagnitude) = q11EdgeS005G027082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G027082F03AtanIndex_exact : atIdx q11EdgeS005G027082F03AtanReduced = q11EdgeS005G027082F03AtanIndex := by
  have hBridge1 : q11EdgeS005G027082F03AtanReduced = N3.frac (9035711206075000000000) (49104756508567623252861) := by simp only [q11EdgeS005G027082F03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (49104756508567623252861 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 49104756508567623252861 ≤ (9035711206075000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G027082F03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (49104756508567623252861 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (9035711206075000000000 : Int) * 8 < (3 : Int) * 49104756508567623252861 := by decide +kernel
  have hBridge25 : q11EdgeS005G027082F03AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G027082F03AtanIndex]
theorem q11EdgeS005G027082F03AtanRatio_exact : (q11EdgeS005G027082F03AtanReduced - (q11EdgeS005G027082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS005G027082F03AtanReduced * ((q11EdgeS005G027082F03AtanIndex : Rat) / 4)) = q11EdgeS005G027082F03AtanRatio := by
  have hBridge1 : q11EdgeS005G027082F03AtanReduced = N3.frac (9035711206075000000000) (49104756508567623252861) := by simp only [q11EdgeS005G027082F03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G027082F03AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G027082F03AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G027082F03AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G027082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (49104756508567623252861 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (196419026034270493011444 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((9035711206075000000000 : Int) * 4 - (1 : Int) * 49104756508567623252861) * (196419026034270493011444 : Int) = (-12961911684267623252861 : Int) * 49104756508567623252861 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G027082F03AtanReduced - ((q11EdgeS005G027082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (-12961911684267623252861) (196419026034270493011444) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (49104756508567623252861 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (49104756508567623252861 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9035711206075000000000 : Int) * (1 : Int) * (49104756508567623252861 : Int) = (2258927801518750000000 : Int) * 49104756508567623252861 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G027082F03AtanReduced * ((q11EdgeS005G027082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (2258927801518750000000) (49104756508567623252861) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (49104756508567623252861 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (49104756508567623252861 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 49104756508567623252861 + (2258927801518750000000 : Int) * 1) * (49104756508567623252861 : Int) = (51363684310086373252861 : Int) * 1 * 49104756508567623252861 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G027082F03AtanReduced * ((q11EdgeS005G027082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (51363684310086373252861) (49104756508567623252861) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (196419026034270493011444 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (49104756508567623252861 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (205454737240345493011444 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (51363684310086373252861 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-12961911684267623252861 : Int) * 49104756508567623252861 * (205454737240345493011444 : Int) = (-12961911684267623252861 : Int) * 196419026034270493011444 * (51363684310086373252861 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G027082F03AtanReduced - ((q11EdgeS005G027082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G027082F03AtanReduced * ((q11EdgeS005G027082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-12961911684267623252861) (205454737240345493011444) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G027082F03AtanRatio = N3.frac (-12961911684267623252861) (205454737240345493011444) := by simp only [q11EdgeS005G027082F03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (205454737240345493011444 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (205454737240345493011444 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-12961911684267623252861 : Int) * 205454737240345493011444 = (-12961911684267623252861 : Int) * 205454737240345493011444 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G027082F03AtanReduced - ((q11EdgeS005G027082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G027082F03AtanReduced * ((q11EdgeS005G027082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G027082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G027082F03AtanDown_exact : rdn q11EdgeS005G027082F03AtanRatio = q11EdgeS005G027082F03AtanDown := by
  have hBridge1 : q11EdgeS005G027082F03AtanRatio = N3.frac (-12961911684267623252861) (205454737240345493011444) := by simp only [q11EdgeS005G027082F03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (205454737240345493011444 : Nat) := by decide +kernel
  have hInt3 : (-69366970101 : Int) * 205454737240345493011444 ≤ (-12961911684267623252861 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-12961911684267623252861 : Int) * 1099511627776 < ((-69366970101 : Int)+1) * 205454737240345493011444 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G027082F03AtanRatio) = N3.frac (-69366970101) 1099511627776 := root129_rdn_cert (-69366970101 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G027082F03AtanDown = N3.frac (-69366970101) (1099511627776) := by simp only [q11EdgeS005G027082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-69366970101 : Int) * 1099511627776 = (-69366970101 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G027082F03AtanRatio) = q11EdgeS005G027082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G027082F03AtanUp_exact : rup q11EdgeS005G027082F03AtanRatio = q11EdgeS005G027082F03AtanUp := by
  have hBridge1 : q11EdgeS005G027082F03AtanRatio = N3.frac (-12961911684267623252861) (205454737240345493011444) := by simp only [q11EdgeS005G027082F03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (205454737240345493011444 : Nat) := by decide +kernel
  have hInt3 : ((-69366970100 : Int)-1) * 205454737240345493011444 < (-12961911684267623252861 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-12961911684267623252861 : Int) * 1099511627776 ≤ (-69366970100 : Int) * 205454737240345493011444 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G027082F03AtanRatio) = N3.frac (-69366970100) 1099511627776 := root129_rup_cert (-69366970100 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G027082F03AtanUp = N3.frac (-17341742525) (274877906944) := by simp only [q11EdgeS005G027082F03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-69366970100 : Int) * 274877906944 = (-17341742525 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G027082F03AtanRatio) = q11EdgeS005G027082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G027082F03AtanH0 : Rat := ((90259122534870684662716892557306182417896120211235859161904858442555242731606259640493206476436373616283198424236888130847 : Rat) / (35 * 2 ^ 400))
def q11EdgeS005G027082F03AtanH1 : Rat := ((74581517129073993665397909381488568942691854931737374271876617850879775943108689092172865530534139 : Rat) / (105 * 2 ^ 320))
def q11EdgeS005G027082F03AtanH2 : Rat := ((12332875854421850544376452157638579477163722974069276703304330014776310607 : Rat) / (35 * 2 ^ 240))
def q11EdgeS005G027082F03AtanH3 : Rat := ((1456991974926815447461570437264869499882334142565 : Rat) / (7 * 2 ^ 160))
def q11EdgeS005G027082F03AtanH4 : Rat := ((1204988911535634879110557 : Rat) / (9 * 2 ^ 80))
def q11EdgeS005G027082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G027082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G027082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G027082F03AtanP1 : Rat := ((4811776540993027950201 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G027082F03AtanP2 : Rat := ((23153193480450828789669024678960399735940401 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G027082F03AtanP3 : Rat := ((111407993238306014856185250793279312380591144211425018074131970601 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G027082F03AtanP4 : Rat := ((536070368343190762787325553707324478381839283808448887451108769265226147968271824040801 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G027082F03AtanP5 : Rat := ((2579450822715256840164091872338029475146323190927405611810867460369541709336442417888174344820159970020151001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G027082F03AtanP6 : Rat := ((12411740957386438726701321570798197618810068580446504358804390117746990557403049199051334813940678287664945530879340701187528301201 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G027082F03AtanH6_exact : hsum (-q11EdgeS005G027082F03AtanDown ^ 2) 6 0 = q11EdgeS005G027082F03AtanH6 := by
  have hBridge1 : q11EdgeS005G027082F03AtanDown = N3.frac (-69366970101) (1099511627776) := by simp only [q11EdgeS005G027082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-69366970101 : Int) * (-69366970101 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4811776540993027950201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G027082F03AtanDown * q11EdgeS005G027082F03AtanDown) = N3.frac (4811776540993027950201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082F03AtanDown ^ 2) = (q11EdgeS005G027082F03AtanDown * q11EdgeS005G027082F03AtanDown) := pow_two q11EdgeS005G027082F03AtanDown
  have hBridge8 : (q11EdgeS005G027082F03AtanDown ^ 2) = N3.frac (4811776540993027950201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G027082F03AtanDown ^ 2)) = N3.frac (-4811776540993027950201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4811776540993027950201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G027082F03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G027082F03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G027082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G027082F03AtanH5_exact : hsum (-q11EdgeS005G027082F03AtanDown ^ 2) 5 1 = q11EdgeS005G027082F03AtanH5 := by
  have hBridge1 : q11EdgeS005G027082F03AtanDown = N3.frac (-69366970101) (1099511627776) := by simp only [q11EdgeS005G027082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-69366970101 : Int) * (-69366970101 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4811776540993027950201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G027082F03AtanDown * q11EdgeS005G027082F03AtanDown) = N3.frac (4811776540993027950201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082F03AtanDown ^ 2) = (q11EdgeS005G027082F03AtanDown * q11EdgeS005G027082F03AtanDown) := pow_two q11EdgeS005G027082F03AtanDown
  have hBridge8 : (q11EdgeS005G027082F03AtanDown ^ 2) = N3.frac (4811776540993027950201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G027082F03AtanDown ^ 2)) = N3.frac (-4811776540993027950201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4811776540993027950201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G027082F03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G027082F03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G027082F03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G027082F03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-4811776540993027950201 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G027082F03AtanDown ^ 2)) * q11EdgeS005G027082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G027082F03AtanDown ^ 2)) * q11EdgeS005G027082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G027082F03AtanDown ^ 2)) * q11EdgeS005G027082F03AtanH6)) = q11EdgeS005G027082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G027082F03AtanDown ^ 2) 5 0 q11EdgeS005G027082F03AtanH6 q11EdgeS005G027082F03AtanH5 q11EdgeS005G027082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b715f5934a2283ac : q11EdgeS005G027082F03AtanH4 = N3.frac (1204988911535634879110557) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G027082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082F03AtanH4_exact : hsum (-q11EdgeS005G027082F03AtanDown ^ 2) 4 2 = q11EdgeS005G027082F03AtanH4 := by
  have hBridge1 : q11EdgeS005G027082F03AtanDown = N3.frac (-69366970101) (1099511627776) := by simp only [q11EdgeS005G027082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-69366970101 : Int) * (-69366970101 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4811776540993027950201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G027082F03AtanDown * q11EdgeS005G027082F03AtanDown) = N3.frac (4811776540993027950201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082F03AtanDown ^ 2) = (q11EdgeS005G027082F03AtanDown * q11EdgeS005G027082F03AtanDown) := pow_two q11EdgeS005G027082F03AtanDown
  have hBridge8 : (q11EdgeS005G027082F03AtanDown ^ 2) = N3.frac (4811776540993027950201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G027082F03AtanDown ^ 2)) = N3.frac (-4811776540993027950201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4811776540993027950201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G027082F03AtanH4 = N3.frac (1204988911535634879110557) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b715f5934a2283ac
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G027082F03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G027082F03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-4811776540993027950201 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-437434230999366177291 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G027082F03AtanDown ^ 2)) * q11EdgeS005G027082F03AtanH5) = N3.frac (-437434230999366177291) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-437434230999366177291 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1204988911535634879110557 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G027082F03AtanDown ^ 2)) * q11EdgeS005G027082F03AtanH5)) = N3.frac (1204988911535634879110557) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1204988911535634879110557 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1204988911535634879110557 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G027082F03AtanDown ^ 2)) * q11EdgeS005G027082F03AtanH5)) = q11EdgeS005G027082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G027082F03AtanDown ^ 2) 4 1 q11EdgeS005G027082F03AtanH5 q11EdgeS005G027082F03AtanH4 q11EdgeS005G027082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_dc4d0ef0164d5187 : q11EdgeS005G027082F03AtanH3 = N3.frac (1456991974926815447461570437264869499882334142565) (((7 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G027082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082F03AtanH3_exact : hsum (-q11EdgeS005G027082F03AtanDown ^ 2) 3 3 = q11EdgeS005G027082F03AtanH3 := by
  have hBridge1 : q11EdgeS005G027082F03AtanDown = N3.frac (-69366970101) (1099511627776) := by simp only [q11EdgeS005G027082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-69366970101 : Int) * (-69366970101 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4811776540993027950201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G027082F03AtanDown * q11EdgeS005G027082F03AtanDown) = N3.frac (4811776540993027950201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082F03AtanDown ^ 2) = (q11EdgeS005G027082F03AtanDown * q11EdgeS005G027082F03AtanDown) := pow_two q11EdgeS005G027082F03AtanDown
  have hBridge8 : (q11EdgeS005G027082F03AtanDown ^ 2) = N3.frac (4811776540993027950201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G027082F03AtanDown ^ 2)) = N3.frac (-4811776540993027950201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4811776540993027950201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G027082F03AtanH3 = N3.frac (1456991974926815447461570437264869499882334142565) (((7 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_dc4d0ef0164d5187
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G027082F03AtanH4 = N3.frac (1204988911535634879110557) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b715f5934a2283ac
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-4811776540993027950201 : Int) * (1204988911535634879110557 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (-644237486298210106016342207344788539085485773 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G027082F03AtanDown ^ 2)) * q11EdgeS005G027082F03AtanH4) = N3.frac (-644237486298210106016342207344788539085485773) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 160 : Nat) : Int) + (-644237486298210106016342207344788539085485773 : Int) * 7) * (((7 * 2 ^ 160 : Nat) : Int) : Int) = (1456991974926815447461570437264869499882334142565 : Int) * 7 * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G027082F03AtanDown ^ 2)) * q11EdgeS005G027082F03AtanH4)) = N3.frac (1456991974926815447461570437264869499882334142565) (((7 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt31 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt32 : (1456991974926815447461570437264869499882334142565 : Int) * ((7 * 2 ^ 160 : Nat) : Int) = (1456991974926815447461570437264869499882334142565 : Int) * ((7 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G027082F03AtanDown ^ 2)) * q11EdgeS005G027082F03AtanH4)) = q11EdgeS005G027082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G027082F03AtanDown ^ 2) 3 2 q11EdgeS005G027082F03AtanH4 q11EdgeS005G027082F03AtanH3 q11EdgeS005G027082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_6bfeda52f0b9701e : q11EdgeS005G027082F03AtanH2 = N3.frac (12332875854421850544376452157638579477163722974069276703304330014776310607) (((35 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G027082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082F03AtanH2_exact : hsum (-q11EdgeS005G027082F03AtanDown ^ 2) 2 4 = q11EdgeS005G027082F03AtanH2 := by
  have hBridge1 : q11EdgeS005G027082F03AtanDown = N3.frac (-69366970101) (1099511627776) := by simp only [q11EdgeS005G027082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-69366970101 : Int) * (-69366970101 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4811776540993027950201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G027082F03AtanDown * q11EdgeS005G027082F03AtanDown) = N3.frac (4811776540993027950201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082F03AtanDown ^ 2) = (q11EdgeS005G027082F03AtanDown * q11EdgeS005G027082F03AtanDown) := pow_two q11EdgeS005G027082F03AtanDown
  have hBridge8 : (q11EdgeS005G027082F03AtanDown ^ 2) = N3.frac (4811776540993027950201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G027082F03AtanDown ^ 2)) = N3.frac (-4811776540993027950201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4811776540993027950201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G027082F03AtanH2 = N3.frac (12332875854421850544376452157638579477163722974069276703304330014776310607) (((35 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6bfeda52f0b9701e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G027082F03AtanH3 = N3.frac (1456991974926815447461570437264869499882334142565) (((7 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_dc4d0ef0164d5187
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt22 : (((7 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt23 : (-4811776540993027950201 : Int) * (1456991974926815447461570437264869499882334142565 : Int) * (((7 * 2 ^ 240 : Nat) : Int) : Int) = (-7010719805367952541326069512370026725732860812011200709382678854405565 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((7 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G027082F03AtanDown ^ 2)) * q11EdgeS005G027082F03AtanH3) = N3.frac (-7010719805367952541326069512370026725732860812011200709382678854405565) (((7 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((7 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt27 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((7 * 2 ^ 240 : Nat) : Int) + (-7010719805367952541326069512370026725732860812011200709382678854405565 : Int) * 5) * (((35 * 2 ^ 240 : Nat) : Int) : Int) = (12332875854421850544376452157638579477163722974069276703304330014776310607 : Int) * 5 * ((7 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G027082F03AtanDown ^ 2)) * q11EdgeS005G027082F03AtanH3)) = N3.frac (12332875854421850544376452157638579477163722974069276703304330014776310607) (((35 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (12332875854421850544376452157638579477163722974069276703304330014776310607 : Int) * ((35 * 2 ^ 240 : Nat) : Int) = (12332875854421850544376452157638579477163722974069276703304330014776310607 : Int) * ((35 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G027082F03AtanDown ^ 2)) * q11EdgeS005G027082F03AtanH3)) = q11EdgeS005G027082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G027082F03AtanDown ^ 2) 2 3 q11EdgeS005G027082F03AtanH3 q11EdgeS005G027082F03AtanH2 q11EdgeS005G027082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b144d25eac342668 : q11EdgeS005G027082F03AtanH1 = N3.frac (74581517129073993665397909381488568942691854931737374271876617850879775943108689092172865530534139) (((105 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G027082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082F03AtanH1_exact : hsum (-q11EdgeS005G027082F03AtanDown ^ 2) 1 5 = q11EdgeS005G027082F03AtanH1 := by
  have hBridge1 : q11EdgeS005G027082F03AtanDown = N3.frac (-69366970101) (1099511627776) := by simp only [q11EdgeS005G027082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-69366970101 : Int) * (-69366970101 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4811776540993027950201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G027082F03AtanDown * q11EdgeS005G027082F03AtanDown) = N3.frac (4811776540993027950201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082F03AtanDown ^ 2) = (q11EdgeS005G027082F03AtanDown * q11EdgeS005G027082F03AtanDown) := pow_two q11EdgeS005G027082F03AtanDown
  have hBridge8 : (q11EdgeS005G027082F03AtanDown ^ 2) = N3.frac (4811776540993027950201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G027082F03AtanDown ^ 2)) = N3.frac (-4811776540993027950201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4811776540993027950201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G027082F03AtanH1 = N3.frac (74581517129073993665397909381488568942691854931737374271876617850879775943108689092172865530534139) (((105 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b144d25eac342668
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G027082F03AtanH2 = N3.frac (12332875854421850544376452157638579477163722974069276703304330014776310607) (((35 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6bfeda52f0b9701e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt22 : (((35 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-4811776540993027950201 : Int) * (12332875854421850544376452157638579477163722974069276703304330014776310607 : Int) * (((35 * 2 ^ 320 : Nat) : Int) : Int) = (-59343042719286406142616778148585022800934450248490892089946140965971486404576719543602504082007 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((35 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G027082F03AtanDown ^ 2)) * q11EdgeS005G027082F03AtanH2) = N3.frac (-59343042719286406142616778148585022800934450248490892089946140965971486404576719543602504082007) (((35 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((35 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 320 : Nat) : Int) + (-59343042719286406142616778148585022800934450248490892089946140965971486404576719543602504082007 : Int) * 3) * (((105 * 2 ^ 320 : Nat) : Int) : Int) = (74581517129073993665397909381488568942691854931737374271876617850879775943108689092172865530534139 : Int) * 3 * ((35 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G027082F03AtanDown ^ 2)) * q11EdgeS005G027082F03AtanH2)) = N3.frac (74581517129073993665397909381488568942691854931737374271876617850879775943108689092172865530534139) (((105 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt31 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt32 : (74581517129073993665397909381488568942691854931737374271876617850879775943108689092172865530534139 : Int) * ((105 * 2 ^ 320 : Nat) : Int) = (74581517129073993665397909381488568942691854931737374271876617850879775943108689092172865530534139 : Int) * ((105 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G027082F03AtanDown ^ 2)) * q11EdgeS005G027082F03AtanH2)) = q11EdgeS005G027082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G027082F03AtanDown ^ 2) 1 4 q11EdgeS005G027082F03AtanH2 q11EdgeS005G027082F03AtanH1 q11EdgeS005G027082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_004e07277b9a65e0 : q11EdgeS005G027082F03AtanH0 = N3.frac (90259122534870684662716892557306182417896120211235859161904858442555242731606259640493206476436373616283198424236888130847) (((35 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G027082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082F03AtanH0_exact : hsum (-q11EdgeS005G027082F03AtanDown ^ 2) 0 6 = q11EdgeS005G027082F03AtanH0 := by
  have hBridge1 : q11EdgeS005G027082F03AtanDown = N3.frac (-69366970101) (1099511627776) := by simp only [q11EdgeS005G027082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-69366970101 : Int) * (-69366970101 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4811776540993027950201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G027082F03AtanDown * q11EdgeS005G027082F03AtanDown) = N3.frac (4811776540993027950201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082F03AtanDown ^ 2) = (q11EdgeS005G027082F03AtanDown * q11EdgeS005G027082F03AtanDown) := pow_two q11EdgeS005G027082F03AtanDown
  have hBridge8 : (q11EdgeS005G027082F03AtanDown ^ 2) = N3.frac (4811776540993027950201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G027082F03AtanDown ^ 2)) = N3.frac (-4811776540993027950201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4811776540993027950201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G027082F03AtanH0 = N3.frac (90259122534870684662716892557306182417896120211235859161904858442555242731606259640493206476436373616283198424236888130847) (((35 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_004e07277b9a65e0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G027082F03AtanH1 = N3.frac (74581517129073993665397909381488568942691854931737374271876617850879775943108689092172865530534139) (((105 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b144d25eac342668
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt22 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-4811776540993027950201 : Int) * (74581517129073993665397909381488568942691854931737374271876617850879775943108689092172865530534139 : Int) * (((35 * 2 ^ 400 : Nat) : Int) : Int) = (-119623198171115975240278462799233183643582537786963787168219036367424038983182171544380888368450483973412594809274137313 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((105 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G027082F03AtanDown ^ 2)) * q11EdgeS005G027082F03AtanH1) = N3.frac (-119623198171115975240278462799233183643582537786963787168219036367424038983182171544380888368450483973412594809274137313) (((35 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 400 : Nat) : Int) + (-119623198171115975240278462799233183643582537786963787168219036367424038983182171544380888368450483973412594809274137313 : Int) * 1) * (((35 * 2 ^ 400 : Nat) : Int) : Int) = (90259122534870684662716892557306182417896120211235859161904858442555242731606259640493206476436373616283198424236888130847 : Int) * 1 * ((35 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G027082F03AtanDown ^ 2)) * q11EdgeS005G027082F03AtanH1)) = N3.frac (90259122534870684662716892557306182417896120211235859161904858442555242731606259640493206476436373616283198424236888130847) (((35 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (90259122534870684662716892557306182417896120211235859161904858442555242731606259640493206476436373616283198424236888130847 : Int) * ((35 * 2 ^ 400 : Nat) : Int) = (90259122534870684662716892557306182417896120211235859161904858442555242731606259640493206476436373616283198424236888130847 : Int) * ((35 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G027082F03AtanDown ^ 2)) * q11EdgeS005G027082F03AtanH1)) = q11EdgeS005G027082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G027082F03AtanDown ^ 2) 0 5 q11EdgeS005G027082F03AtanH1 q11EdgeS005G027082F03AtanH0 q11EdgeS005G027082F03AtanH1_exact hBridge33
theorem q11EdgeS005G027082F03AtanP0_exact : (q11EdgeS005G027082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G027082F03AtanP0 := by
  have hBridge1 : q11EdgeS005G027082F03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G027082F03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G027082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_adf72e4a9c07f097 : q11EdgeS005G027082F03AtanP1 = N3.frac (4811776540993027950201) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G027082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082F03AtanP1_exact : (q11EdgeS005G027082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G027082F03AtanP1 := by
  have hBridge1 : q11EdgeS005G027082F03AtanP1 = N3.frac (4811776540993027950201) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_adf72e4a9c07f097
  have hBridge2 : q11EdgeS005G027082F03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G027082F03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G027082F03AtanDown = N3.frac (-69366970101) (1099511627776) := by simp only [q11EdgeS005G027082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-69366970101 : Int) * (-69366970101 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4811776540993027950201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G027082F03AtanDown * q11EdgeS005G027082F03AtanDown) = N3.frac (4811776540993027950201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082F03AtanDown ^ 2) = (q11EdgeS005G027082F03AtanDown * q11EdgeS005G027082F03AtanDown) := pow_two q11EdgeS005G027082F03AtanDown
  have hBridge10 : (q11EdgeS005G027082F03AtanDown ^ 2) = N3.frac (4811776540993027950201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4811776540993027950201 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4811776540993027950201 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G027082F03AtanP0 * (q11EdgeS005G027082F03AtanDown ^ 2)) = N3.frac (4811776540993027950201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4811776540993027950201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (4811776540993027950201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G027082F03AtanP0 * (q11EdgeS005G027082F03AtanDown ^ 2)) = q11EdgeS005G027082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082F03AtanDown ^ 2) 0 q11EdgeS005G027082F03AtanP0 q11EdgeS005G027082F03AtanP1 q11EdgeS005G027082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_5c62259024b78e52 : q11EdgeS005G027082F03AtanP2 = N3.frac (23153193480450828789669024678960399735940401) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G027082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082F03AtanP2_exact : (q11EdgeS005G027082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G027082F03AtanP2 := by
  have hBridge1 : q11EdgeS005G027082F03AtanP2 = N3.frac (23153193480450828789669024678960399735940401) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5c62259024b78e52
  have hBridge2 : q11EdgeS005G027082F03AtanP1 = N3.frac (4811776540993027950201) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_adf72e4a9c07f097
  have hBridge3 : q11EdgeS005G027082F03AtanDown = N3.frac (-69366970101) (1099511627776) := by simp only [q11EdgeS005G027082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-69366970101 : Int) * (-69366970101 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4811776540993027950201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G027082F03AtanDown * q11EdgeS005G027082F03AtanDown) = N3.frac (4811776540993027950201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082F03AtanDown ^ 2) = (q11EdgeS005G027082F03AtanDown * q11EdgeS005G027082F03AtanDown) := pow_two q11EdgeS005G027082F03AtanDown
  have hBridge10 : (q11EdgeS005G027082F03AtanDown ^ 2) = N3.frac (4811776540993027950201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4811776540993027950201 : Int) * (4811776540993027950201 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (23153193480450828789669024678960399735940401 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G027082F03AtanP1 * (q11EdgeS005G027082F03AtanDown ^ 2)) = N3.frac (23153193480450828789669024678960399735940401) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (23153193480450828789669024678960399735940401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (23153193480450828789669024678960399735940401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G027082F03AtanP1 * (q11EdgeS005G027082F03AtanDown ^ 2)) = q11EdgeS005G027082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082F03AtanDown ^ 2) 1 q11EdgeS005G027082F03AtanP1 q11EdgeS005G027082F03AtanP2 q11EdgeS005G027082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_519937023cf087fc : q11EdgeS005G027082F03AtanP3 = N3.frac (111407993238306014856185250793279312380591144211425018074131970601) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G027082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082F03AtanP3_exact : (q11EdgeS005G027082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G027082F03AtanP3 := by
  have hBridge1 : q11EdgeS005G027082F03AtanP3 = N3.frac (111407993238306014856185250793279312380591144211425018074131970601) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_519937023cf087fc
  have hBridge2 : q11EdgeS005G027082F03AtanP2 = N3.frac (23153193480450828789669024678960399735940401) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5c62259024b78e52
  have hBridge3 : q11EdgeS005G027082F03AtanDown = N3.frac (-69366970101) (1099511627776) := by simp only [q11EdgeS005G027082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-69366970101 : Int) * (-69366970101 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4811776540993027950201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G027082F03AtanDown * q11EdgeS005G027082F03AtanDown) = N3.frac (4811776540993027950201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082F03AtanDown ^ 2) = (q11EdgeS005G027082F03AtanDown * q11EdgeS005G027082F03AtanDown) := pow_two q11EdgeS005G027082F03AtanDown
  have hBridge10 : (q11EdgeS005G027082F03AtanDown ^ 2) = N3.frac (4811776540993027950201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (23153193480450828789669024678960399735940401 : Int) * (4811776540993027950201 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (111407993238306014856185250793279312380591144211425018074131970601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G027082F03AtanP2 * (q11EdgeS005G027082F03AtanDown ^ 2)) = N3.frac (111407993238306014856185250793279312380591144211425018074131970601) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (111407993238306014856185250793279312380591144211425018074131970601 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (111407993238306014856185250793279312380591144211425018074131970601 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G027082F03AtanP2 * (q11EdgeS005G027082F03AtanDown ^ 2)) = q11EdgeS005G027082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082F03AtanDown ^ 2) 2 q11EdgeS005G027082F03AtanP2 q11EdgeS005G027082F03AtanP3 q11EdgeS005G027082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_59a5b97a125f201f : q11EdgeS005G027082F03AtanP4 = N3.frac (536070368343190762787325553707324478381839283808448887451108769265226147968271824040801) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G027082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082F03AtanP4_exact : (q11EdgeS005G027082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G027082F03AtanP4 := by
  have hBridge1 : q11EdgeS005G027082F03AtanP4 = N3.frac (536070368343190762787325553707324478381839283808448887451108769265226147968271824040801) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_59a5b97a125f201f
  have hBridge2 : q11EdgeS005G027082F03AtanP3 = N3.frac (111407993238306014856185250793279312380591144211425018074131970601) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_519937023cf087fc
  have hBridge3 : q11EdgeS005G027082F03AtanDown = N3.frac (-69366970101) (1099511627776) := by simp only [q11EdgeS005G027082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-69366970101 : Int) * (-69366970101 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4811776540993027950201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G027082F03AtanDown * q11EdgeS005G027082F03AtanDown) = N3.frac (4811776540993027950201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082F03AtanDown ^ 2) = (q11EdgeS005G027082F03AtanDown * q11EdgeS005G027082F03AtanDown) := pow_two q11EdgeS005G027082F03AtanDown
  have hBridge10 : (q11EdgeS005G027082F03AtanDown ^ 2) = N3.frac (4811776540993027950201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (111407993238306014856185250793279312380591144211425018074131970601 : Int) * (4811776540993027950201 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (536070368343190762787325553707324478381839283808448887451108769265226147968271824040801 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G027082F03AtanP3 * (q11EdgeS005G027082F03AtanDown ^ 2)) = N3.frac (536070368343190762787325553707324478381839283808448887451108769265226147968271824040801) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (536070368343190762787325553707324478381839283808448887451108769265226147968271824040801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (536070368343190762787325553707324478381839283808448887451108769265226147968271824040801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G027082F03AtanP3 * (q11EdgeS005G027082F03AtanDown ^ 2)) = q11EdgeS005G027082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082F03AtanDown ^ 2) 3 q11EdgeS005G027082F03AtanP3 q11EdgeS005G027082F03AtanP4 q11EdgeS005G027082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d18a865a8d1cd9c5 : q11EdgeS005G027082F03AtanP5 = N3.frac (2579450822715256840164091872338029475146323190927405611810867460369541709336442417888174344820159970020151001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G027082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082F03AtanP5_exact : (q11EdgeS005G027082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G027082F03AtanP5 := by
  have hBridge1 : q11EdgeS005G027082F03AtanP5 = N3.frac (2579450822715256840164091872338029475146323190927405611810867460369541709336442417888174344820159970020151001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d18a865a8d1cd9c5
  have hBridge2 : q11EdgeS005G027082F03AtanP4 = N3.frac (536070368343190762787325553707324478381839283808448887451108769265226147968271824040801) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_59a5b97a125f201f
  have hBridge3 : q11EdgeS005G027082F03AtanDown = N3.frac (-69366970101) (1099511627776) := by simp only [q11EdgeS005G027082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-69366970101 : Int) * (-69366970101 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4811776540993027950201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G027082F03AtanDown * q11EdgeS005G027082F03AtanDown) = N3.frac (4811776540993027950201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082F03AtanDown ^ 2) = (q11EdgeS005G027082F03AtanDown * q11EdgeS005G027082F03AtanDown) := pow_two q11EdgeS005G027082F03AtanDown
  have hBridge10 : (q11EdgeS005G027082F03AtanDown ^ 2) = N3.frac (4811776540993027950201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (536070368343190762787325553707324478381839283808448887451108769265226147968271824040801 : Int) * (4811776540993027950201 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (2579450822715256840164091872338029475146323190927405611810867460369541709336442417888174344820159970020151001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G027082F03AtanP4 * (q11EdgeS005G027082F03AtanDown ^ 2)) = N3.frac (2579450822715256840164091872338029475146323190927405611810867460369541709336442417888174344820159970020151001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2579450822715256840164091872338029475146323190927405611810867460369541709336442417888174344820159970020151001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (2579450822715256840164091872338029475146323190927405611810867460369541709336442417888174344820159970020151001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G027082F03AtanP4 * (q11EdgeS005G027082F03AtanDown ^ 2)) = q11EdgeS005G027082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082F03AtanDown ^ 2) 4 q11EdgeS005G027082F03AtanP4 q11EdgeS005G027082F03AtanP5 q11EdgeS005G027082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_6a54553be4310922 : q11EdgeS005G027082F03AtanP6 = N3.frac (12411740957386438726701321570798197618810068580446504358804390117746990557403049199051334813940678287664945530879340701187528301201) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G027082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082F03AtanP6_exact : (q11EdgeS005G027082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G027082F03AtanP6 := by
  have hBridge1 : q11EdgeS005G027082F03AtanP6 = N3.frac (12411740957386438726701321570798197618810068580446504358804390117746990557403049199051334813940678287664945530879340701187528301201) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_6a54553be4310922
  have hBridge2 : q11EdgeS005G027082F03AtanP5 = N3.frac (2579450822715256840164091872338029475146323190927405611810867460369541709336442417888174344820159970020151001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d18a865a8d1cd9c5
  have hBridge3 : q11EdgeS005G027082F03AtanDown = N3.frac (-69366970101) (1099511627776) := by simp only [q11EdgeS005G027082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-69366970101 : Int) * (-69366970101 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4811776540993027950201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G027082F03AtanDown * q11EdgeS005G027082F03AtanDown) = N3.frac (4811776540993027950201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082F03AtanDown ^ 2) = (q11EdgeS005G027082F03AtanDown * q11EdgeS005G027082F03AtanDown) := pow_two q11EdgeS005G027082F03AtanDown
  have hBridge10 : (q11EdgeS005G027082F03AtanDown ^ 2) = N3.frac (4811776540993027950201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2579450822715256840164091872338029475146323190927405611810867460369541709336442417888174344820159970020151001 : Int) * (4811776540993027950201 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (12411740957386438726701321570798197618810068580446504358804390117746990557403049199051334813940678287664945530879340701187528301201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G027082F03AtanP5 * (q11EdgeS005G027082F03AtanDown ^ 2)) = N3.frac (12411740957386438726701321570798197618810068580446504358804390117746990557403049199051334813940678287664945530879340701187528301201) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12411740957386438726701321570798197618810068580446504358804390117746990557403049199051334813940678287664945530879340701187528301201 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (12411740957386438726701321570798197618810068580446504358804390117746990557403049199051334813940678287664945530879340701187528301201 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G027082F03AtanP5 * (q11EdgeS005G027082F03AtanDown ^ 2)) = q11EdgeS005G027082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082F03AtanDown ^ 2) 5 q11EdgeS005G027082F03AtanP5 q11EdgeS005G027082F03AtanP6 q11EdgeS005G027082F03AtanP5_exact hBridge19
def q11EdgeS005G027082F03AtanSeries : QI := ⟨((-7569086798220262876967061705375739822720314922487480252740164222281969909687145095266467565864018575455809603671272930135263157748485367657831541458408319467 : Rat) / (35 * 2 ^ 520)), ((-7569086798110997041741350249065482530667103093159738932506923368044001254521689517432741656277910955862758754416062543854416830481305761529397955697591440917 : Rat) / (35 * 2 ^ 520))⟩
def q11EdgeS005G027082F03AtanShifted : QI := ⟨((2084843624739276958387250162677196819512682075693453717596081050391274363578114333290620122256935714735469892885920277535141375486128871843957649002618091668145324370921477 : Rat) / (3337860107421875 * 2 ^ 520)), ((2084843624749697360481707729359519191193664508754632886567874329060916272652350420985286023536864454418367502279837484843438694723445140398619672102594341466294441935140859 : Rat) / (3337860107421875 * 2 ^ 520))⟩
def q11EdgeS005G027082F03AtanPositive : QI := ⟨((15911561175918909422714072090271715041074737056072038875582694689332725649791085206527228310340281894833129643017639666990461239588701009878850236194697767425302232293410821 : Rat) / (3337860107421875 * 2 ^ 520)), ((15911561175929329824865813992592219895480950308827701029718279203808121192681278893163576553057292439226484479027260197048899075798249579676173561284227011601884599090444283 : Rat) / (3337860107421875 * 2 ^ 520))⟩
def q11EdgeS005G027082F03AtanValue : QI := ⟨((1527027095111 : Rat) / 1099511627776), ((1527027095113 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_c471f67604ce4b45 : q11EdgeS005G027082F03AtanSeries.lo = N3.frac (-7569086798220262876967061705375739822720314922487480252740164222281969909687145095266467565864018575455809603671272930135263157748485367657831541458408319467) (((35 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G027082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_09b414d02bd5f098 : q11EdgeS005G027082F03AtanSeries.hi = N3.frac (-7569086798110997041741350249065482530667103093159738932506923368044001254521689517432741656277910955862758754416062543854416830481305761529397955697591440917) (((35 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G027082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082F03AtanSeries_exact : atser q11EdgeS005G027082F03AtanRatio = q11EdgeS005G027082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G027082F03AtanRatio q11EdgeS005G027082F03AtanDown q11EdgeS005G027082F03AtanUp q11EdgeS005G027082F03AtanH0 q11EdgeS005G027082F03AtanP6 q11EdgeS005G027082F03AtanSeries
    q11EdgeS005G027082F03AtanDown_exact q11EdgeS005G027082F03AtanUp_exact q11EdgeS005G027082F03AtanH0_exact q11EdgeS005G027082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G027082F03AtanDown = N3.frac (-69366970101) (1099511627776) := by simp only [q11EdgeS005G027082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G027082F03AtanUp = N3.frac (-17341742525) (274877906944) := by simp only [q11EdgeS005G027082F03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G027082F03AtanH0 = N3.frac (90259122534870684662716892557306182417896120211235859161904858442555242731606259640493206476436373616283198424236888130847) (((35 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_004e07277b9a65e0
  have hBridge7 : q11EdgeS005G027082F03AtanP6 = N3.frac (12411740957386438726701321570798197618810068580446504358804390117746990557403049199051334813940678287664945530879340701187528301201) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_6a54553be4310922
  have hInt8 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-69366970101 : Int) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : q11EdgeS005G027082F03AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt14 : (((35 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt15 : (-69366970101 : Int) * (90259122534870684662716892557306182417896120211235859161904858442555242731606259640493206476436373616283198424236888130847 : Int) * (((35 * 2 ^ 440 : Nat) : Int) : Int) = (-6261001854218870112900081955450287384884652058016699646742901233791366948604128980186535262544581489669581871842690532713745624805547 : Int) * 1099511627776 * ((35 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G027082F03AtanDown * q11EdgeS005G027082F03AtanH0) = N3.frac (-6261001854218870112900081955450287384884652058016699646742901233791366948604128980186535262544581489669581871842690532713745624805547) (((35 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G027082F03AtanDown) = N3.frac (69366970101) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-69366970101) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (69366970101 : Int) * (12411740957386438726701321570798197618810068580446504358804390117746990557403049199051334813940678287664945530879340701187528301201 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (860964863892382210257959083758744928928687422417592181087150305405295363478106637996825939602763428768114153746300798657867650863501089391301 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G027082F03AtanDown) * q11EdgeS005G027082F03AtanP6) = N3.frac (860964863892382210257959083758744928928687422417592181087150305405295363478106637996825939602763428768114153746300798657867650863501089391301) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (860964863892382210257959083758744928928687422417592181087150305405295363478106637996825939602763428768114153746300798657867650863501089391301 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (66228066453260170019843006442980379148360570955199398545165408108099643344469741384371226123289494520624165672792369127528280835653929953177 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G027082F03AtanDown) * q11EdgeS005G027082F03AtanP6) / (13 : Rat)) = N3.frac (66228066453260170019843006442980379148360570955199398545165408108099643344469741384371226123289494520624165672792369127528280835653929953177) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((35 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt32 : (((35 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt33 : ((-6261001854218870112900081955450287384884652058016699646742901233791366948604128980186535262544581489669581871842690532713745624805547 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (66228066453260170019843006442980379148360570955199398545165408108099643344469741384371226123289494520624165672792369127528280835653929953177 : Int) * ((35 * 2 ^ 440 : Nat) : Int)) * (((35 * 2 ^ 520 : Nat) : Int) : Int) = (-7569086798220262876967061705375739822720314922487480252740164222281969909687145095266467565864018575455809603671272930135263157748485367657831541458408319467 : Int) * ((35 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G027082F03AtanDown * q11EdgeS005G027082F03AtanH0) - (((-q11EdgeS005G027082F03AtanDown) * q11EdgeS005G027082F03AtanP6) / (13 : Rat))) = N3.frac (-7569086798220262876967061705375739822720314922487480252740164222281969909687145095266467565864018575455809603671272930135263157748485367657831541458408319467) (((35 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((35 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt36 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt37 : (((35 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt38 : ((-6261001854218870112900081955450287384884652058016699646742901233791366948604128980186535262544581489669581871842690532713745624805547 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (66228066453260170019843006442980379148360570955199398545165408108099643344469741384371226123289494520624165672792369127528280835653929953177 : Int) * ((35 * 2 ^ 440 : Nat) : Int)) * (((35 * 2 ^ 520 : Nat) : Int) : Int) = (-7569086798220258241002409977163838433709863913860939867500197358324071748108577528291433452982121669469980973406656486443666062282646440678173045683311597077 : Int) * ((35 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G027082F03AtanDown * q11EdgeS005G027082F03AtanH0) + (((-q11EdgeS005G027082F03AtanDown) * q11EdgeS005G027082F03AtanP6) / (13 : Rat))) = N3.frac (-7569086798220258241002409977163838433709863913860939867500197358324071748108577528291433452982121669469980973406656486443666062282646440678173045683311597077) (((35 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-17341742525 : Int) * 1099511627776 - (-69366970101 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge44 : (q11EdgeS005G027082F03AtanUp - q11EdgeS005G027082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((35 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((35 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt48 : ((-7569086798220258241002409977163838433709863913860939867500197358324071748108577528291433452982121669469980973406656486443666062282646440678173045683311597077 : Int) * 1099511627776 + (1 : Int) * ((35 * 2 ^ 520 : Nat) : Int)) * (((35 * 2 ^ 520 : Nat) : Int) : Int) = (-7569086798110997041741350249065482530667103093159738932506923368044001254521689517432741656277910955862758754416062543854416830481305761529397955697591440917 : Int) * ((35 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G027082F03AtanDown * q11EdgeS005G027082F03AtanH0) + (((-q11EdgeS005G027082F03AtanDown) * q11EdgeS005G027082F03AtanP6) / (13 : Rat))) + (q11EdgeS005G027082F03AtanUp - q11EdgeS005G027082F03AtanDown)) = N3.frac (-7569086798110997041741350249065482530667103093159738932506923368044001254521689517432741656277910955862758754416062543854416830481305761529397955697591440917) (((35 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G027082F03AtanSeries.lo = N3.frac (-7569086798220262876967061705375739822720314922487480252740164222281969909687145095266467565864018575455809603671272930135263157748485367657831541458408319467) (((35 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c471f67604ce4b45
  have hBridge53 : q11EdgeS005G027082F03AtanSeries.hi = N3.frac (-7569086798110997041741350249065482530667103093159738932506923368044001254521689517432741656277910955862758754416062543854416830481305761529397955697591440917) (((35 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_09b414d02bd5f098
  have hInt54 : (((35 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt55 : (((35 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt56 : (-7569086798220262876967061705375739822720314922487480252740164222281969909687145095266467565864018575455809603671272930135263157748485367657831541458408319467 : Int) * ((35 * 2 ^ 520 : Nat) : Int) = (-7569086798220262876967061705375739822720314922487480252740164222281969909687145095266467565864018575455809603671272930135263157748485367657831541458408319467 : Int) * ((35 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G027082F03AtanDown * q11EdgeS005G027082F03AtanH0) - (((-q11EdgeS005G027082F03AtanDown) * q11EdgeS005G027082F03AtanP6) / (13 : Rat))) = q11EdgeS005G027082F03AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((35 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt59 : (((35 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt60 : (-7569086798110997041741350249065482530667103093159738932506923368044001254521689517432741656277910955862758754416062543854416830481305761529397955697591440917 : Int) * ((35 * 2 ^ 520 : Nat) : Int) = (-7569086798110997041741350249065482530667103093159738932506923368044001254521689517432741656277910955862758754416062543854416830481305761529397955697591440917 : Int) * ((35 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G027082F03AtanDown * q11EdgeS005G027082F03AtanH0) + (((-q11EdgeS005G027082F03AtanDown) * q11EdgeS005G027082F03AtanP6) / (13 : Rat))) + (q11EdgeS005G027082F03AtanUp - q11EdgeS005G027082F03AtanDown)) = q11EdgeS005G027082F03AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_64b1d457ad3a3509 : q11EdgeS005G027082F03AtanShifted.lo = N3.frac (2084843624739276958387250162677196819512682075693453717596081050391274363578114333290620122256935714735469892885920277535141375486128871843957649002618091668145324370921477) (((3337860107421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G027082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cb8f73e2d1539708 : q11EdgeS005G027082F03AtanShifted.hi = N3.frac (2084843624749697360481707729359519191193664508754632886567874329060916272652350420985286023536864454418367502279837484843438694723445140398619672102594341466294441935140859) (((3337860107421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G027082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082F03AtanShifted_exact : atanS q11EdgeS005G027082F03AtanReduced = q11EdgeS005G027082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G027082F03AtanReduced q11EdgeS005G027082F03AtanRatio q11EdgeS005G027082F03AtanIndex q11EdgeS005G027082F03AtanSeries q11EdgeS005G027082F03AtanShifted
    q11EdgeS005G027082F03AtanIndex_exact q11EdgeS005G027082F03AtanRatio_exact q11EdgeS005G027082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G027082F03AtanSeries.lo = N3.frac (-7569086798220262876967061705375739822720314922487480252740164222281969909687145095266467565864018575455809603671272930135263157748485367657831541458408319467) (((35 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c471f67604ce4b45
  have hBridge9 : q11EdgeS005G027082F03AtanSeries.hi = N3.frac (-7569086798110997041741350249065482530667103093159738932506923368044001254521689517432741656277910955862758754416062543854416830481305761529397955697591440917) (((35 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_09b414d02bd5f098
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((35 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt12 : (((3337860107421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3337860107421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3337860107421874)
  have hInt13 : ((244978663126864154172 : Int) * ((35 * 2 ^ 520 : Nat) : Int) + (-7569086798220262876967061705375739822720314922487480252740164222281969909687145095266467565864018575455809603671272930135263157748485367657831541458408319467 : Int) * 1000000000000000000000) * (((3337860107421875 * 2 ^ 520 : Nat) : Int) : Int) = (2084843624739276958387250162677196819512682075693453717596081050391274363578114333290620122256935714735469892885920277535141375486128871843957649002618091668145324370921477 : Int) * 1000000000000000000000 * ((35 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G027082F03AtanSeries.lo) = N3.frac (2084843624739276958387250162677196819512682075693453717596081050391274363578114333290620122256935714735469892885920277535141375486128871843957649002618091668145324370921477) (((3337860107421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((35 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt17 : (((3337860107421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3337860107421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3337860107421874)
  have hInt18 : ((244978663126864154174 : Int) * ((35 * 2 ^ 520 : Nat) : Int) + (-7569086798110997041741350249065482530667103093159738932506923368044001254521689517432741656277910955862758754416062543854416830481305761529397955697591440917 : Int) * 1000000000000000000000) * (((3337860107421875 * 2 ^ 520 : Nat) : Int) : Int) = (2084843624749697360481707729359519191193664508754632886567874329060916272652350420985286023536864454418367502279837484843438694723445140398619672102594341466294441935140859 : Int) * 1000000000000000000000 * ((35 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G027082F03AtanSeries.hi) = N3.frac (2084843624749697360481707729359519191193664508754632886567874329060916272652350420985286023536864454418367502279837484843438694723445140398619672102594341466294441935140859) (((3337860107421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G027082F03AtanShifted.lo = N3.frac (2084843624739276958387250162677196819512682075693453717596081050391274363578114333290620122256935714735469892885920277535141375486128871843957649002618091668145324370921477) (((3337860107421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_64b1d457ad3a3509
  have hBridge21 : q11EdgeS005G027082F03AtanShifted.hi = N3.frac (2084843624749697360481707729359519191193664508754632886567874329060916272652350420985286023536864454418367502279837484843438694723445140398619672102594341466294441935140859) (((3337860107421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cb8f73e2d1539708
  have hInt22 : (((3337860107421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3337860107421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3337860107421874)
  have hInt23 : (((3337860107421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3337860107421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3337860107421874)
  have hInt24 : (2084843624739276958387250162677196819512682075693453717596081050391274363578114333290620122256935714735469892885920277535141375486128871843957649002618091668145324370921477 : Int) * ((3337860107421875 * 2 ^ 520 : Nat) : Int) = (2084843624739276958387250162677196819512682075693453717596081050391274363578114333290620122256935714735469892885920277535141375486128871843957649002618091668145324370921477 : Int) * ((3337860107421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G027082F03AtanSeries.lo) = q11EdgeS005G027082F03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((3337860107421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3337860107421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3337860107421874)
  have hInt27 : (((3337860107421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3337860107421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3337860107421874)
  have hInt28 : (2084843624749697360481707729359519191193664508754632886567874329060916272652350420985286023536864454418367502279837484843438694723445140398619672102594341466294441935140859 : Int) * ((3337860107421875 * 2 ^ 520 : Nat) : Int) = (2084843624749697360481707729359519191193664508754632886567874329060916272652350420985286023536864454418367502279837484843438694723445140398619672102594341466294441935140859 : Int) * ((3337860107421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G027082F03AtanSeries.hi) = q11EdgeS005G027082F03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G027082F03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_88fb505e096ab0da : q11EdgeS005G027082F03AtanPositive.lo = N3.frac (15911561175918909422714072090271715041074737056072038875582694689332725649791085206527228310340281894833129643017639666990461239588701009878850236194697767425302232293410821) (((3337860107421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G027082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ad9d1723b9bc6ae3 : q11EdgeS005G027082F03AtanPositive.hi = N3.frac (15911561175929329824865813992592219895480950308827701029718279203808121192681278893163576553057292439226484479027260197048899075798249579676173561284227011601884599090444283) (((3337860107421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G027082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082F03AtanPositive_exact : atanP q11EdgeS005G027082F03AtanMagnitude = q11EdgeS005G027082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G027082F03AtanMagnitude q11EdgeS005G027082F03AtanReduced q11EdgeS005G027082F03AtanShifted q11EdgeS005G027082F03AtanPositive
    q11EdgeS005G027082F03AtanReduced_exact q11EdgeS005G027082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G027082F03AtanMagnitude = N3.frac (49104756508567623252861) (9035711206075000000000) := by simp only [q11EdgeS005G027082F03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (9035711206075000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 9035711206075000000000 < (49104756508567623252861 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G027082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G027082F03AtanShifted.lo = N3.frac (2084843624739276958387250162677196819512682075693453717596081050391274363578114333290620122256935714735469892885920277535141375486128871843957649002618091668145324370921477) (((3337860107421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_64b1d457ad3a3509
  have hBridge24 : q11EdgeS005G027082F03AtanShifted.hi = N3.frac (2084843624749697360481707729359519191193664508754632886567874329060916272652350420985286023536864454418367502279837484843438694723445140398619672102594341466294441935140859) (((3337860107421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cb8f73e2d1539708
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((3337860107421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3337860107421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3337860107421874)
  have hInt32 : (((3337860107421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3337860107421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3337860107421874)
  have hInt33 : ((157079632679489661923 : Int) * ((3337860107421875 * 2 ^ 520 : Nat) : Int) - (2084843624749697360481707729359519191193664508754632886567874329060916272652350420985286023536864454418367502279837484843438694723445140398619672102594341466294441935140859 : Int) * 100000000000000000000) * (((3337860107421875 * 2 ^ 520 : Nat) : Int) : Int) = (15911561175918909422714072090271715041074737056072038875582694689332725649791085206527228310340281894833129643017639666990461239588701009878850236194697767425302232293410821 : Int) * 100000000000000000000 * ((3337860107421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G027082F03AtanShifted.hi) = N3.frac (15911561175918909422714072090271715041074737056072038875582694689332725649791085206527228310340281894833129643017639666990461239588701009878850236194697767425302232293410821) (((3337860107421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((3337860107421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3337860107421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3337860107421874)
  have hInt42 : (((3337860107421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3337860107421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3337860107421874)
  have hInt43 : ((314159265358979323847 : Int) * ((3337860107421875 * 2 ^ 520 : Nat) : Int) - (2084843624739276958387250162677196819512682075693453717596081050391274363578114333290620122256935714735469892885920277535141375486128871843957649002618091668145324370921477 : Int) * 200000000000000000000) * (((3337860107421875 * 2 ^ 520 : Nat) : Int) : Int) = (15911561175929329824865813992592219895480950308827701029718279203808121192681278893163576553057292439226484479027260197048899075798249579676173561284227011601884599090444283 : Int) * 200000000000000000000 * ((3337860107421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G027082F03AtanShifted.lo) = N3.frac (15911561175929329824865813992592219895480950308827701029718279203808121192681278893163576553057292439226484479027260197048899075798249579676173561284227011601884599090444283) (((3337860107421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G027082F03AtanPositive.lo = N3.frac (15911561175918909422714072090271715041074737056072038875582694689332725649791085206527228310340281894833129643017639666990461239588701009878850236194697767425302232293410821) (((3337860107421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_88fb505e096ab0da
  have hBridge46 : q11EdgeS005G027082F03AtanPositive.hi = N3.frac (15911561175929329824865813992592219895480950308827701029718279203808121192681278893163576553057292439226484479027260197048899075798249579676173561284227011601884599090444283) (((3337860107421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ad9d1723b9bc6ae3
  have hInt47 : (((3337860107421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3337860107421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3337860107421874)
  have hInt48 : (((3337860107421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3337860107421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3337860107421874)
  have hInt49 : (15911561175918909422714072090271715041074737056072038875582694689332725649791085206527228310340281894833129643017639666990461239588701009878850236194697767425302232293410821 : Int) * ((3337860107421875 * 2 ^ 520 : Nat) : Int) = (15911561175918909422714072090271715041074737056072038875582694689332725649791085206527228310340281894833129643017639666990461239588701009878850236194697767425302232293410821 : Int) * ((3337860107421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G027082F03AtanShifted.hi) = q11EdgeS005G027082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((3337860107421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3337860107421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3337860107421874)
  have hInt52 : (((3337860107421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3337860107421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3337860107421874)
  have hInt53 : (15911561175929329824865813992592219895480950308827701029718279203808121192681278893163576553057292439226484479027260197048899075798249579676173561284227011601884599090444283 : Int) * ((3337860107421875 * 2 ^ 520 : Nat) : Int) = (15911561175929329824865813992592219895480950308827701029718279203808121192681278893163576553057292439226484479027260197048899075798249579676173561284227011601884599090444283 : Int) * ((3337860107421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G027082F03AtanShifted.lo) = q11EdgeS005G027082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G027082F03AtanValue_exact : atanI q11EdgeS005G027082F03AtanArgument = q11EdgeS005G027082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G027082F03AtanArgument q11EdgeS005G027082F03AtanMagnitude q11EdgeS005G027082F03AtanPositive q11EdgeS005G027082F03AtanValue
    q11EdgeS005G027082F03AtanMagnitude_exact q11EdgeS005G027082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G027082F03AtanArgument = N3.frac (49104756508567623252861) (9035711206075000000000) := by simp only [q11EdgeS005G027082F03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (9035711206075000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 9035711206075000000000 ≤ (49104756508567623252861 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G027082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G027082F03AtanPositive.lo = N3.frac (15911561175918909422714072090271715041074737056072038875582694689332725649791085206527228310340281894833129643017639666990461239588701009878850236194697767425302232293410821) (((3337860107421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_88fb505e096ab0da
  have hBridge10 : q11EdgeS005G027082F03AtanPositive.hi = N3.frac (15911561175929329824865813992592219895480950308827701029718279203808121192681278893163576553057292439226484479027260197048899075798249579676173561284227011601884599090444283) (((3337860107421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ad9d1723b9bc6ae3
  have hInt11 : 0 < ((3337860107421875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 3337860107421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3337860107421874)
  have hInt12 : (1527027095111 : Int) * ((3337860107421875 * 2 ^ 520 : Nat) : Int) ≤ (15911561175918909422714072090271715041074737056072038875582694689332725649791085206527228310340281894833129643017639666990461239588701009878850236194697767425302232293410821 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4539005620022394788911949407338570572797067588251316631945054470244724985686898848857743583165357852425979801355915813160605091142159073523429854154549917694605436802564096 rfl
  have hInt13 : (15911561175918909422714072090271715041074737056072038875582694689332725649791085206527228310340281894833129643017639666990461239588701009878850236194697767425302232293410821 : Int) * 1099511627776 < ((1527027095111 : Int)+1) * ((3337860107421875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 6917861507614101756134214531558026459961179572899410131246465318091743301729462093233701739975306697602123593090544435371655306768439802163219992408266082305394563197435903 rfl
  have hBridge14 : (rdn q11EdgeS005G027082F03AtanPositive.lo) = N3.frac (1527027095111) 1099511627776 := root129_rdn_cert (1527027095111 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((3337860107421875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 3337860107421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3337860107421874)
  have hInt16 : ((1527027095113 : Int)-1) * ((3337860107421875 * 2 ^ 520 : Nat) : Int) < (15911561175929329824865813992592219895480950308827701029718279203808121192681278893163576553057292439226484479027260197048899075798249579676173561284227011601884599090444283 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4539491824328170218110869598727393005600633121435729584814322746560340719720252424943698850518179480897285807530377259096366505219279774797900205740780815239562648363204607 rfl
  have hInt17 : (15911561175929329824865813992592219895480950308827701029718279203808121192681278893163576553057292439226484479027260197048899075798249579676173561284227011601884599090444283 : Int) * 1099511627776 ≤ (1527027095113 : Int) * ((3337860107421875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 6917375303308326326935294340169204027157614039714997178377197041776127567696108517147746472622485069130817586916082989435893892691319100888749640822035184760437351636795392 rfl
  have hBridge18 : (rup q11EdgeS005G027082F03AtanPositive.hi) = N3.frac (1527027095113) 1099511627776 := root129_rup_cert (1527027095113 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G027082F03AtanValue.lo = N3.frac (1527027095111) (1099511627776) := by simp only [q11EdgeS005G027082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G027082F03AtanValue.hi = N3.frac (1527027095113) (1099511627776) := by simp only [q11EdgeS005G027082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1527027095111 : Int) * 1099511627776 = (1527027095111 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G027082F03AtanPositive.lo) = q11EdgeS005G027082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1527027095113 : Int) * 1099511627776 = (1527027095113 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G027082F03AtanPositive.hi) = q11EdgeS005G027082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G027082F03 : EV := ⟨⟨((2160439364391 : Rat) / 1099511627776), ((2160439364397 : Rat) / 1099511627776)⟩, ⟨((355374406525 : Rat) / 274877906944), ((1421497626101 : Rat) / 1099511627776)⟩, ⟨((1527027095111 : Rat) / 1099511627776), ((1527027095113 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G027082F03AtU_exact : edge q11EdgeS005G027082F03U q11EdgeS005G027082Y = q11EdgeS005G027082F03 := by
  refine q11Edge082_exact q11EdgeS005G027082F03U q11EdgeS005G027082Y q11EdgeS005G027082F03LogArgument q11EdgeS005G027082F03AtanArgument q11EdgeS005G027082F03LogValue q11EdgeS005G027082F03AtanValue q11EdgeS005G027082F03
    q11EdgeS005G027082F03LogArgument_exact q11EdgeS005G027082F03AtanArgument_exact q11EdgeS005G027082F03LogValue_exact q11EdgeS005G027082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G027082F03U = N3.frac (49104756508567623252861) (13704999256244439445000) := by simp only [q11EdgeS005G027082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G027082Y = N3.frac (1807142241215000000) (2740999851248887889) := by simp only [q11EdgeS005G027082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt17 : 0 < (13704999256244439445000 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 13704999256244439445000 ≤ (49104756508567623252861 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G027082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (2740999851248887889 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 2740999851248887889 ≤ (1807142241215000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G027082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G027082F03LogValue.lo = N3.frac (355374406525) (137438953472) := by simp only [q11EdgeS005G027082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G027082F03LogValue.hi = N3.frac (1421497626101) (549755813888) := by simp only [q11EdgeS005G027082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (355374406525 : Int) * (274877906944 : Int) = (355374406525 : Int) * 2 * 137438953472 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082F03LogValue.lo) = N3.frac (355374406525) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (1421497626101 : Int) * (1099511627776 : Int) = (1421497626101 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082F03LogValue.hi) = N3.frac (1421497626101) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G027082F03AtanValue.lo = N3.frac (1527027095111) (1099511627776) := by simp only [q11EdgeS005G027082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G027082F03AtanValue.hi = N3.frac (1527027095113) (1099511627776) := by simp only [q11EdgeS005G027082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((355374406525 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (80496499581 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082F03LogValue.lo) - (1 : Rat)) = N3.frac (80496499581) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (13704999256244439445000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (3767201510225548236680153006080000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (49104756508567623252861 : Int) * (80496499581 : Int) * (3767201510225548236680153006080000 : Int) = (3952761011717020708084091343551241 : Int) * 13704999256244439445000 * 274877906944 := by decide +kernel
  have hBridge47 : (q11EdgeS005G027082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082F03LogValue.lo) - (1 : Rat))) = N3.frac (3952761011717020708084091343551241) (3767201510225548236680153006080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (47090018877819352958501912576 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (1807142241215000000 : Int) * (1527027095111 : Int) * (47090018877819352958501912576 : Int) = (43118049485233179831247890625 : Int) * 2740999851248887889 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G027082Y * q11EdgeS005G027082F03AtanValue.lo) = N3.frac (43118049485233179831247890625) (47090018877819352958501912576) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (3767201510225548236680153006080000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (47090018877819352958501912576 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (3767201510225548236680153006080000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((3952761011717020708084091343551241 : Int) * 47090018877819352958501912576 + (43118049485233179831247890625 : Int) * 3767201510225548236680153006080000) * (3767201510225548236680153006080000 : Int) = (7402204970535675094583922593551241 : Int) * 3767201510225548236680153006080000 * 47090018877819352958501912576 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G027082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G027082Y * q11EdgeS005G027082F03AtanValue.lo)) = N3.frac (7402204970535675094583922593551241) (3767201510225548236680153006080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((1421497626101 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (321985998325 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082F03LogValue.hi) - (1 : Rat)) = N3.frac (321985998325) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (13704999256244439445000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (602752241636087717868824480972800 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (49104756508567623252861 : Int) * (321985998325 : Int) * (602752241636087717868824480972800 : Int) = (632441761876687503553797319898313 : Int) * 13704999256244439445000 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G027082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082F03LogValue.hi) - (1 : Rat))) = N3.frac (632441761876687503553797319898313) (602752241636087717868824480972800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (47090018877819352958501912576 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (1807142241215000000 : Int) * (1527027095113 : Int) * (47090018877819352958501912576 : Int) = (43118049485289653026285859375 : Int) * 2740999851248887889 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G027082Y * q11EdgeS005G027082F03AtanValue.hi) = N3.frac (43118049485289653026285859375) (47090018877819352958501912576) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (602752241636087717868824480972800 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (47090018877819352958501912576 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (602752241636087717868824480972800 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((632441761876687503553797319898313 : Int) * 47090018877819352958501912576 + (43118049485289653026285859375 : Int) * 602752241636087717868824480972800) * (602752241636087717868824480972800 : Int) = (1184352795288395062290256319898313 : Int) * 602752241636087717868824480972800 * 47090018877819352958501912576 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G027082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G027082Y * q11EdgeS005G027082F03AtanValue.hi)) = N3.frac (1184352795288395062290256319898313) (602752241636087717868824480972800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (3767201510225548236680153006080000 : Nat) := by decide +kernel
  have hInt79 : (2160439364391 : Int) * 3767201510225548236680153006080000 ≤ (7402204970535675094583922593551241 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (7402204970535675094583922593551241 : Int) * 1099511627776 < ((2160439364391 : Int)+1) * 3767201510225548236680153006080000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G027082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G027082Y * q11EdgeS005G027082F03AtanValue.lo))) = N3.frac (2160439364391) 1099511627776 := root129_rdn_cert (2160439364391 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (602752241636087717868824480972800 : Nat) := by decide +kernel
  have hInt83 : ((2160439364397 : Int)-1) * 602752241636087717868824480972800 < (1184352795288395062290256319898313 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (1184352795288395062290256319898313 : Int) * 1099511627776 ≤ (2160439364397 : Int) * 602752241636087717868824480972800 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G027082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G027082Y * q11EdgeS005G027082F03AtanValue.hi))) = N3.frac (2160439364397) 1099511627776 := root129_rup_cert (2160439364397 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G027082F03.g.lo = N3.frac (2160439364391) (1099511627776) := by simp only [q11EdgeS005G027082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (2160439364391 : Int) * 1099511627776 = (2160439364391 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G027082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G027082Y * q11EdgeS005G027082F03AtanValue.lo))) = q11EdgeS005G027082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G027082F03.g.hi = N3.frac (2160439364397) (1099511627776) := by simp only [q11EdgeS005G027082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (2160439364397 : Int) * 1099511627776 = (2160439364397 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G027082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G027082Y * q11EdgeS005G027082F03AtanValue.hi))) = q11EdgeS005G027082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G027082F03.l.lo = N3.frac (355374406525) (274877906944) := by simp only [q11EdgeS005G027082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (355374406525 : Int) * 274877906944 = (355374406525 : Int) * 274877906944 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082F03LogValue.lo) = q11EdgeS005G027082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G027082F03.l.hi = N3.frac (1421497626101) (1099511627776) := by simp only [q11EdgeS005G027082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1421497626101 : Int) * 1099511627776 = (1421497626101 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082F03LogValue.hi) = q11EdgeS005G027082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G027082F03.a.lo = N3.frac (1527027095111) (1099511627776) := by simp only [q11EdgeS005G027082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1527027095111 : Int) * 1099511627776 = (1527027095111 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G027082F03AtanValue.lo = q11EdgeS005G027082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G027082F03.a.hi = N3.frac (1527027095113) (1099511627776) := by simp only [q11EdgeS005G027082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (1527027095113 : Int) * 1099511627776 = (1527027095113 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G027082F03AtanValue.hi = q11EdgeS005G027082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G027082F03_exact : edge (q11EdgeS005G027082X + frequencyEdge 3) q11EdgeS005G027082Y = q11EdgeS005G027082F03 := by
  rw [q11EdgeS005G027082F03U_exact]
  exact q11EdgeS005G027082F03AtU_exact

end Li2Lean.P0.Q11Data
end
