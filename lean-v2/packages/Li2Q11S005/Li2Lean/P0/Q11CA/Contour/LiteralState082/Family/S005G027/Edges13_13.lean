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

def q11EdgeS005G027082F04U : Rat := ((62809755764812062697861 : Rat) / 13704999256244439445000)
def q11EdgeS005G027082F04LogArgument : Rat := ((4026709496234931474248973741266865285773975321 : Rat) / 187827004613660638359783856482271908025000000)
def q11EdgeS005G027082F04AtanArgument : Rat := ((62809755764812062697861 : Rat) / 9035711206075000000000)
theorem q11EdgeS005G027082F04U_exact : q11EdgeS005G027082X + frequencyEdge 4 = q11EdgeS005G027082F04U := by
  have hBridge1 : q11EdgeS005G027082X = N3.frac (1137259111712085195361) (13704999256244439445000) := by simp only [q11EdgeS005G027082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (13704999256244439445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (13704999256244439445000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1137259111712085195361 : Int) * 2 + (9 : Int) * 13704999256244439445000) * (13704999256244439445000 : Int) = (62809755764812062697861 : Int) * 13704999256244439445000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G027082X + frequencyEdge 4) = N3.frac (62809755764812062697861) (13704999256244439445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G027082F04U = N3.frac (62809755764812062697861) (13704999256244439445000) := by simp only [q11EdgeS005G027082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (13704999256244439445000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (13704999256244439445000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (62809755764812062697861 : Int) * 13704999256244439445000 = (62809755764812062697861 : Int) * 13704999256244439445000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G027082X + frequencyEdge 4) = q11EdgeS005G027082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G027082F04LogArgument_exact : q11EdgeS005G027082F04U ^ 2 + q11EdgeS005G027082Y ^ 2 = q11EdgeS005G027082F04LogArgument := by
  have hBridge1 : q11EdgeS005G027082F04U = N3.frac (62809755764812062697861) (13704999256244439445000) := by simp only [q11EdgeS005G027082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (13704999256244439445000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (13704999256244439445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (187827004613660638359783856482271908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (62809755764812062697861 : Int) * (62809755764812062697861 : Int) * (187827004613660638359783856482271908025000000 : Int) = (3945065419235342143132068116266865285773975321 : Int) * 13704999256244439445000 * 13704999256244439445000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G027082F04U * q11EdgeS005G027082F04U) = N3.frac (3945065419235342143132068116266865285773975321) (187827004613660638359783856482271908025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082F04U ^ 2) = (q11EdgeS005G027082F04U * q11EdgeS005G027082F04U) := pow_two q11EdgeS005G027082F04U
  have hBridge8 : (q11EdgeS005G027082F04U ^ 2) = N3.frac (3945065419235342143132068116266865285773975321) (187827004613660638359783856482271908025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((3945065419235342143132068116266865285773975321 : Int) * 7513080184546425534391354259290876321 + (3265763079983573244676225000000000000 : Int) * 187827004613660638359783856482271908025000000) * (187827004613660638359783856482271908025000000 : Int) = (4026709496234931474248973741266865285773975321 : Int) * 187827004613660638359783856482271908025000000 * 7513080184546425534391354259290876321 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G027082F04U ^ 2) + (q11EdgeS005G027082Y ^ 2)) = N3.frac (4026709496234931474248973741266865285773975321) (187827004613660638359783856482271908025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G027082F04LogArgument = N3.frac (4026709496234931474248973741266865285773975321) (187827004613660638359783856482271908025000000) := by simp only [q11EdgeS005G027082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (187827004613660638359783856482271908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (187827004613660638359783856482271908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4026709496234931474248973741266865285773975321 : Int) * 187827004613660638359783856482271908025000000 = (4026709496234931474248973741266865285773975321 : Int) * 187827004613660638359783856482271908025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G027082F04U ^ 2) + (q11EdgeS005G027082Y ^ 2)) = q11EdgeS005G027082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G027082F04AtanArgument_exact : q11EdgeS005G027082F04U / q11EdgeS005G027082Y = q11EdgeS005G027082F04AtanArgument := by
  have hBridge1 : q11EdgeS005G027082F04U = N3.frac (62809755764812062697861) (13704999256244439445000) := by simp only [q11EdgeS005G027082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G027082Y = N3.frac (1807142241215000000) (2740999851248887889) := by simp only [q11EdgeS005G027082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (13704999256244439445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (9035711206075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1807142241215000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (62809755764812062697861 : Int) * 2740999851248887889 * (9035711206075000000000 : Int) = (62809755764812062697861 : Int) * 13704999256244439445000 * (1807142241215000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G027082F04U / q11EdgeS005G027082Y) = N3.frac (62809755764812062697861) (9035711206075000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G027082F04AtanArgument = N3.frac (62809755764812062697861) (9035711206075000000000) := by simp only [q11EdgeS005G027082F04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (9035711206075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (9035711206075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (62809755764812062697861 : Int) * 9035711206075000000000 = (62809755764812062697861 : Int) * 9035711206075000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G027082F04U / q11EdgeS005G027082Y) = q11EdgeS005G027082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G027082F04LogK : Int := 5
def q11EdgeS005G027082F04LogDown : Rat := ((736617639509 : Rat) / 1099511627776)
def q11EdgeS005G027082F04LogUp : Rat := ((368308819755 : Rat) / 549755813888)
def q11EdgeS005G027082F04LogY : Rat := ((-362893988267 : Rat) / 1836129267285)
theorem q11EdgeS005G027082F04LogK_exact : logRed q11EdgeS005G027082F04LogArgument = q11EdgeS005G027082F04LogK := by
  have hBridge1 : q11EdgeS005G027082F04LogArgument = N3.frac (4026709496234931474248973741266865285773975321) (187827004613660638359783856482271908025000000) := by simp only [q11EdgeS005G027082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (187827004613660638359783856482271908025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-56695371899547196868377272560870989221080919 : Int) * 4026709496234931474248973741266865285773975321 + (1215457771314923338653981021834962413990071970 : Int) * 187827004613660638359783856482271908025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G027082F04LogArgument.num = (4026709496234931474248973741266865285773975321 : Int) ∧ q11EdgeS005G027082F04LogArgument.den = (187827004613660638359783856482271908025000000 : Nat) := N3.canonical hInt2 (-56695371899547196868377272560870989221080919) (1215457771314923338653981021834962413990071970) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 151 ≤ 4026709496234931474248973741266865285773975321 := by decide +kernel
  have hInt6 : (4026709496234931474248973741266865285773975321 : Nat) < 2 ^ (151 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 4026709496234931474248973741266865285773975321 = 151 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 147 ≤ 187827004613660638359783856482271908025000000 := by decide +kernel
  have hInt9 : (187827004613660638359783856482271908025000000 : Nat) < 2 ^ (147 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 187827004613660638359783856482271908025000000 = 147 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (187827004613660638359783856482271908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (3005232073818570213756541703716350528400000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4026709496234931474248973741266865285773975321 : Int) * 1 * (3005232073818570213756541703716350528400000000 : Int) = (4026709496234931474248973741266865285773975321 : Int) * 187827004613660638359783856482271908025000000 * (16 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G027082F04LogArgument / pow2z (4 : Int)) = N3.frac (4026709496234931474248973741266865285773975321) (3005232073818570213756541703716350528400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (3005232073818570213756541703716350528400000000 : Int) := by decide +kernel
  have hInt41 : (4 : Int) * 3005232073818570213756541703716350528400000000 < (4026709496234931474248973741266865285773975321 : Int) * 3 := by decide +kernel
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS005G027082F04LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (151 : Int) - 147 = 4 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G027082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G027082F04LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4026709496234931474248973741266865285773975321 : Int) - (Nat.log2 187827004613660638359783856482271908025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS005G027082F04LogArgument (4) he hBridge42
theorem q11EdgeS005G027082F04LogDown_exact : rdn (q11EdgeS005G027082F04LogArgument / pow2z q11EdgeS005G027082F04LogK) = q11EdgeS005G027082F04LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 5) = 32 := by decide +kernel
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G027082F04LogK = pow2z (5 : Int) := by simp only [q11EdgeS005G027082F04LogK]
  have hBridge8 : pow2z q11EdgeS005G027082F04LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082F04LogArgument = N3.frac (4026709496234931474248973741266865285773975321) (187827004613660638359783856482271908025000000) := by simp only [q11EdgeS005G027082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (187827004613660638359783856482271908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6010464147637140427513083407432701056800000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4026709496234931474248973741266865285773975321 : Int) * 1 * (6010464147637140427513083407432701056800000000 : Int) = (4026709496234931474248973741266865285773975321 : Int) * 187827004613660638359783856482271908025000000 * (32 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G027082F04LogArgument / pow2z q11EdgeS005G027082F04LogK) = N3.frac (4026709496234931474248973741266865285773975321) (6010464147637140427513083407432701056800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6010464147637140427513083407432701056800000000 : Nat) := by decide +kernel
  have hInt17 : (736617639509 : Int) * 6010464147637140427513083407432701056800000000 ≤ (4026709496234931474248973741266865285773975321 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (4026709496234931474248973741266865285773975321 : Int) * 1099511627776 < ((736617639509 : Int)+1) * 6010464147637140427513083407432701056800000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G027082F04LogArgument / pow2z q11EdgeS005G027082F04LogK)) = N3.frac (736617639509) 1099511627776 := root129_rdn_cert (736617639509 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G027082F04LogDown = N3.frac (736617639509) (1099511627776) := by simp only [q11EdgeS005G027082F04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (736617639509 : Int) * 1099511627776 = (736617639509 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G027082F04LogArgument / pow2z q11EdgeS005G027082F04LogK)) = q11EdgeS005G027082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G027082F04LogUp_exact : rup (q11EdgeS005G027082F04LogArgument / pow2z q11EdgeS005G027082F04LogK) = q11EdgeS005G027082F04LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 5) = 32 := by decide +kernel
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G027082F04LogK = pow2z (5 : Int) := by simp only [q11EdgeS005G027082F04LogK]
  have hBridge8 : pow2z q11EdgeS005G027082F04LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082F04LogArgument = N3.frac (4026709496234931474248973741266865285773975321) (187827004613660638359783856482271908025000000) := by simp only [q11EdgeS005G027082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (187827004613660638359783856482271908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6010464147637140427513083407432701056800000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4026709496234931474248973741266865285773975321 : Int) * 1 * (6010464147637140427513083407432701056800000000 : Int) = (4026709496234931474248973741266865285773975321 : Int) * 187827004613660638359783856482271908025000000 * (32 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G027082F04LogArgument / pow2z q11EdgeS005G027082F04LogK) = N3.frac (4026709496234931474248973741266865285773975321) (6010464147637140427513083407432701056800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6010464147637140427513083407432701056800000000 : Nat) := by decide +kernel
  have hInt17 : ((736617639510 : Int)-1) * 6010464147637140427513083407432701056800000000 < (4026709496234931474248973741266865285773975321 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (4026709496234931474248973741266865285773975321 : Int) * 1099511627776 ≤ (736617639510 : Int) * 6010464147637140427513083407432701056800000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G027082F04LogArgument / pow2z q11EdgeS005G027082F04LogK)) = N3.frac (736617639510) 1099511627776 := root129_rup_cert (736617639510 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G027082F04LogUp = N3.frac (368308819755) (549755813888) := by simp only [q11EdgeS005G027082F04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (736617639510 : Int) * 549755813888 = (368308819755 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G027082F04LogArgument / pow2z q11EdgeS005G027082F04LogK)) = q11EdgeS005G027082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G027082F04LogY_exact : logCoordinate q11EdgeS005G027082F04LogDown = q11EdgeS005G027082F04LogY := by
  have hBridge1 : q11EdgeS005G027082F04LogDown = N3.frac (736617639509) (1099511627776) := by simp only [q11EdgeS005G027082F04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((736617639509 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-362893988267 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G027082F04LogDown - (1 : Rat)) = N3.frac (-362893988267) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((736617639509 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1836129267285 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G027082F04LogDown + (1 : Rat)) = N3.frac (1836129267285) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1836129267285 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1836129267285 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-362893988267 : Int) * 1099511627776 * (1836129267285 : Int) = (-362893988267 : Int) * 1099511627776 * (1836129267285 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G027082F04LogDown - (1 : Rat)) / (q11EdgeS005G027082F04LogDown + (1 : Rat))) = N3.frac (-362893988267) (1836129267285) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G027082F04LogDown = ((q11EdgeS005G027082F04LogDown - (1 : Rat)) / (q11EdgeS005G027082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G027082F04LogDown = N3.frac (-362893988267) (1836129267285) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G027082F04LogY = N3.frac (-362893988267) (1836129267285) := by simp only [q11EdgeS005G027082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1836129267285 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1836129267285 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-362893988267 : Int) * 1836129267285 = (-362893988267 : Int) * 1836129267285 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G027082F04LogDown = q11EdgeS005G027082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G027082F04LogH0 : Rat := ((3776014095294484909171686004659606991214658231488881511330099889488041418097806405026897103870378109036542569444674541839452 : Rat) / 3726325147681284365712564700781471421542621420723706619478482738842238203665674572849465293922099076345238965422908173828125)
def q11EdgeS005G027082F04LogH1 : Rat := ((377311681689657974802051719380199611756145789443622625315229369205631884568345629054704862777049143 : Rat) / 1105284910661326222838621756707674500518546610077543994258091197351485645424710923132768597364453125)
def q11EdgeS005G027082F04LogH2 : Rat := ((67455691950387345820572990684024519771007897060788587330705839778606527712 : Rat) / 327844373563534509170232276459086175805534636507948316552928866450128078125)
def q11EdgeS005G027082F04LogH3 : Rat := ((14327495734707665377009941673219442029338835491983 : Rat) / 97243644820009885631432895425141285453058166783125)
def q11EdgeS005G027082F04LogH4 : Rat := ((472472913190975635641396 : Rat) / 4120564171998451187109275)
def q11EdgeS005G027082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G027082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G027082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G027082F04LogP1 : Rat := ((131692046720329533663289 : Rat) / 3371370686180550971271225)
def q11EdgeS005G027082F04LogP2 : Rat := ((17342795169389456683563444066159400668026297521 : Rat) / 11366140303637519099777870893847682715292513000625)
def q11EdgeS005G027082F04LogP3 : Rat := ((2283908191708341678271093012983238610338485340303291600715482549406569 : Rat) / 38319472234698838734182993352360721847400152319110842194498179195469515625)
def q11EdgeS005G027082F04LogP4 : Rat := ((300772544287398273541629395419554177182206105506876203153656680799283150680828979615610745441 : Rat) / 129189145401973194877241504030767149411258694684388259069127542547576244270420757249284641250390625)
def q11EdgeS005G027082F04LogP5 : Rat := ((39609351954488437224827377549636389921764856404190844780541869898063567482548146117037965278026243119556244785815449 : Rat) / 435544497780929341446923146844587568751734971253420254224757722721820049779104820203184255133751840092300658296184072265625)
def q11EdgeS005G027082F04LogP6 : Rat := ((5216236628152467203561820034926484659213785370435652307878320138664356514095558167494262461573832959922638307272030003546123450094060351761 : Rat) / 1468381952345855213697626216457981006808716495860411992661167273386016015921618052374427315414479002301661252878611143204783216357425288672119140625)
theorem q11EdgeS005G027082F04LogH6_exact : hsum (q11EdgeS005G027082F04LogY ^ 2) 6 0 = q11EdgeS005G027082F04LogH6 := by
  have hBridge1 : q11EdgeS005G027082F04LogY = N3.frac (-362893988267) (1836129267285) := by simp only [q11EdgeS005G027082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1836129267285 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1836129267285 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3371370686180550971271225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-362893988267 : Int) * (-362893988267 : Int) * (3371370686180550971271225 : Int) = (131692046720329533663289 : Int) * 1836129267285 * 1836129267285 := by decide +kernel
  have hBridge6 : (q11EdgeS005G027082F04LogY * q11EdgeS005G027082F04LogY) = N3.frac (131692046720329533663289) (3371370686180550971271225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082F04LogY ^ 2) = (q11EdgeS005G027082F04LogY * q11EdgeS005G027082F04LogY) := pow_two q11EdgeS005G027082F04LogY
  have hBridge8 : (q11EdgeS005G027082F04LogY ^ 2) = N3.frac (131692046720329533663289) (3371370686180550971271225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082F04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G027082F04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G027082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G027082F04LogH5_exact : hsum (q11EdgeS005G027082F04LogY ^ 2) 5 1 = q11EdgeS005G027082F04LogH5 := by
  have hBridge1 : q11EdgeS005G027082F04LogY = N3.frac (-362893988267) (1836129267285) := by simp only [q11EdgeS005G027082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1836129267285 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1836129267285 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3371370686180550971271225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-362893988267 : Int) * (-362893988267 : Int) * (3371370686180550971271225 : Int) = (131692046720329533663289 : Int) * 1836129267285 * 1836129267285 := by decide +kernel
  have hBridge6 : (q11EdgeS005G027082F04LogY * q11EdgeS005G027082F04LogY) = N3.frac (131692046720329533663289) (3371370686180550971271225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082F04LogY ^ 2) = (q11EdgeS005G027082F04LogY * q11EdgeS005G027082F04LogY) := pow_two q11EdgeS005G027082F04LogY
  have hBridge8 : (q11EdgeS005G027082F04LogY ^ 2) = N3.frac (131692046720329533663289) (3371370686180550971271225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082F04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G027082F04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G027082F04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G027082F04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3371370686180550971271225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (131692046720329533663289 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3371370686180550971271225 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G027082F04LogY ^ 2) * q11EdgeS005G027082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G027082F04LogY ^ 2) * q11EdgeS005G027082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G027082F04LogY ^ 2) * q11EdgeS005G027082F04LogH6)) = q11EdgeS005G027082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G027082F04LogY ^ 2) 5 0 q11EdgeS005G027082F04LogH6 q11EdgeS005G027082F04LogH5 q11EdgeS005G027082F04LogH6_exact hBridge32
theorem q11EdgeS005G027082F04LogH4_exact : hsum (q11EdgeS005G027082F04LogY ^ 2) 4 2 = q11EdgeS005G027082F04LogH4 := by
  have hBridge1 : q11EdgeS005G027082F04LogY = N3.frac (-362893988267) (1836129267285) := by simp only [q11EdgeS005G027082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1836129267285 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1836129267285 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3371370686180550971271225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-362893988267 : Int) * (-362893988267 : Int) * (3371370686180550971271225 : Int) = (131692046720329533663289 : Int) * 1836129267285 * 1836129267285 := by decide +kernel
  have hBridge6 : (q11EdgeS005G027082F04LogY * q11EdgeS005G027082F04LogY) = N3.frac (131692046720329533663289) (3371370686180550971271225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082F04LogY ^ 2) = (q11EdgeS005G027082F04LogY * q11EdgeS005G027082F04LogY) := pow_two q11EdgeS005G027082F04LogY
  have hBridge8 : (q11EdgeS005G027082F04LogY ^ 2) = N3.frac (131692046720329533663289) (3371370686180550971271225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082F04LogH4 = N3.frac (472472913190975635641396) (4120564171998451187109275) := by simp only [q11EdgeS005G027082F04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G027082F04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G027082F04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3371370686180550971271225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (37085077547986060683983475 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (131692046720329533663289 : Int) * (1 : Int) * (37085077547986060683983475 : Int) = (131692046720329533663289 : Int) * 3371370686180550971271225 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G027082F04LogY ^ 2) * q11EdgeS005G027082F04LogH5) = N3.frac (131692046720329533663289) (37085077547986060683983475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (37085077547986060683983475 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (4120564171998451187109275 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 37085077547986060683983475 + (131692046720329533663289 : Int) * 9) * (4120564171998451187109275 : Int) = (472472913190975635641396 : Int) * 9 * 37085077547986060683983475 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G027082F04LogY ^ 2) * q11EdgeS005G027082F04LogH5)) = N3.frac (472472913190975635641396) (4120564171998451187109275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4120564171998451187109275 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4120564171998451187109275 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (472472913190975635641396 : Int) * 4120564171998451187109275 = (472472913190975635641396 : Int) * 4120564171998451187109275 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G027082F04LogY ^ 2) * q11EdgeS005G027082F04LogH5)) = q11EdgeS005G027082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G027082F04LogY ^ 2) 4 1 q11EdgeS005G027082F04LogH5 q11EdgeS005G027082F04LogH4 q11EdgeS005G027082F04LogH5_exact hBridge32
theorem q11EdgeS005G027082F04LogH3_exact : hsum (q11EdgeS005G027082F04LogY ^ 2) 3 3 = q11EdgeS005G027082F04LogH3 := by
  have hBridge1 : q11EdgeS005G027082F04LogY = N3.frac (-362893988267) (1836129267285) := by simp only [q11EdgeS005G027082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1836129267285 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1836129267285 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3371370686180550971271225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-362893988267 : Int) * (-362893988267 : Int) * (3371370686180550971271225 : Int) = (131692046720329533663289 : Int) * 1836129267285 * 1836129267285 := by decide +kernel
  have hBridge6 : (q11EdgeS005G027082F04LogY * q11EdgeS005G027082F04LogY) = N3.frac (131692046720329533663289) (3371370686180550971271225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082F04LogY ^ 2) = (q11EdgeS005G027082F04LogY * q11EdgeS005G027082F04LogY) := pow_two q11EdgeS005G027082F04LogY
  have hBridge8 : (q11EdgeS005G027082F04LogY ^ 2) = N3.frac (131692046720329533663289) (3371370686180550971271225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082F04LogH3 = N3.frac (14327495734707665377009941673219442029338835491983) (97243644820009885631432895425141285453058166783125) := by simp only [q11EdgeS005G027082F04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G027082F04LogH4 = N3.frac (472472913190975635641396) (4120564171998451187109275) := by simp only [q11EdgeS005G027082F04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3371370686180550971271225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4120564171998451187109275 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (13891949260001412233061842203591612207579738111875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (131692046720329533663289 : Int) * (472472913190975635641396 : Int) * (13891949260001412233061842203591612207579738111875 : Int) = (62220924958036163421157067089689974537013911444 : Int) * 3371370686180550971271225 * 4120564171998451187109275 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G027082F04LogY ^ 2) * q11EdgeS005G027082F04LogH4) = N3.frac (62220924958036163421157067089689974537013911444) (13891949260001412233061842203591612207579738111875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (13891949260001412233061842203591612207579738111875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (97243644820009885631432895425141285453058166783125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 13891949260001412233061842203591612207579738111875 + (62220924958036163421157067089689974537013911444 : Int) * 7) * (97243644820009885631432895425141285453058166783125 : Int) = (14327495734707665377009941673219442029338835491983 : Int) * 7 * 13891949260001412233061842203591612207579738111875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G027082F04LogY ^ 2) * q11EdgeS005G027082F04LogH4)) = N3.frac (14327495734707665377009941673219442029338835491983) (97243644820009885631432895425141285453058166783125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (97243644820009885631432895425141285453058166783125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (97243644820009885631432895425141285453058166783125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (14327495734707665377009941673219442029338835491983 : Int) * 97243644820009885631432895425141285453058166783125 = (14327495734707665377009941673219442029338835491983 : Int) * 97243644820009885631432895425141285453058166783125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G027082F04LogY ^ 2) * q11EdgeS005G027082F04LogH4)) = q11EdgeS005G027082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G027082F04LogY ^ 2) 3 2 q11EdgeS005G027082F04LogH4 q11EdgeS005G027082F04LogH3 q11EdgeS005G027082F04LogH4_exact hBridge32
theorem q11EdgeS005G027082F04LogH2_exact : hsum (q11EdgeS005G027082F04LogY ^ 2) 2 4 = q11EdgeS005G027082F04LogH2 := by
  have hBridge1 : q11EdgeS005G027082F04LogY = N3.frac (-362893988267) (1836129267285) := by simp only [q11EdgeS005G027082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1836129267285 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1836129267285 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3371370686180550971271225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-362893988267 : Int) * (-362893988267 : Int) * (3371370686180550971271225 : Int) = (131692046720329533663289 : Int) * 1836129267285 * 1836129267285 := by decide +kernel
  have hBridge6 : (q11EdgeS005G027082F04LogY * q11EdgeS005G027082F04LogY) = N3.frac (131692046720329533663289) (3371370686180550971271225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082F04LogY ^ 2) = (q11EdgeS005G027082F04LogY * q11EdgeS005G027082F04LogY) := pow_two q11EdgeS005G027082F04LogY
  have hBridge8 : (q11EdgeS005G027082F04LogY ^ 2) = N3.frac (131692046720329533663289) (3371370686180550971271225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082F04LogH2 = N3.frac (67455691950387345820572990684024519771007897060788587330705839778606527712) (327844373563534509170232276459086175805534636507948316552928866450128078125) := by simp only [q11EdgeS005G027082F04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G027082F04LogH3 = N3.frac (14327495734707665377009941673219442029338835491983) (97243644820009885631432895425141285453058166783125) := by simp only [q11EdgeS005G027082F04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3371370686180550971271225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (97243644820009885631432895425141285453058166783125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (327844373563534509170232276459086175805534636507948316552928866450128078125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (131692046720329533663289 : Int) * (14327495734707665377009941673219442029338835491983 : Int) * (327844373563534509170232276459086175805534636507948316552928866450128078125 : Int) = (1886817237680443986526535392207284609900969759198924020120066488580912087 : Int) * 3371370686180550971271225 * 97243644820009885631432895425141285453058166783125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G027082F04LogY ^ 2) * q11EdgeS005G027082F04LogH3) = N3.frac (1886817237680443986526535392207284609900969759198924020120066488580912087) (327844373563534509170232276459086175805534636507948316552928866450128078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (327844373563534509170232276459086175805534636507948316552928866450128078125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (327844373563534509170232276459086175805534636507948316552928866450128078125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 327844373563534509170232276459086175805534636507948316552928866450128078125 + (1886817237680443986526535392207284609900969759198924020120066488580912087 : Int) * 5) * (327844373563534509170232276459086175805534636507948316552928866450128078125 : Int) = (67455691950387345820572990684024519771007897060788587330705839778606527712 : Int) * 5 * 327844373563534509170232276459086175805534636507948316552928866450128078125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G027082F04LogY ^ 2) * q11EdgeS005G027082F04LogH3)) = N3.frac (67455691950387345820572990684024519771007897060788587330705839778606527712) (327844373563534509170232276459086175805534636507948316552928866450128078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (327844373563534509170232276459086175805534636507948316552928866450128078125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (327844373563534509170232276459086175805534636507948316552928866450128078125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (67455691950387345820572990684024519771007897060788587330705839778606527712 : Int) * 327844373563534509170232276459086175805534636507948316552928866450128078125 = (67455691950387345820572990684024519771007897060788587330705839778606527712 : Int) * 327844373563534509170232276459086175805534636507948316552928866450128078125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G027082F04LogY ^ 2) * q11EdgeS005G027082F04LogH3)) = q11EdgeS005G027082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G027082F04LogY ^ 2) 2 3 q11EdgeS005G027082F04LogH3 q11EdgeS005G027082F04LogH2 q11EdgeS005G027082F04LogH3_exact hBridge32
theorem q11EdgeS005G027082F04LogH1_exact : hsum (q11EdgeS005G027082F04LogY ^ 2) 1 5 = q11EdgeS005G027082F04LogH1 := by
  have hBridge1 : q11EdgeS005G027082F04LogY = N3.frac (-362893988267) (1836129267285) := by simp only [q11EdgeS005G027082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1836129267285 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1836129267285 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3371370686180550971271225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-362893988267 : Int) * (-362893988267 : Int) * (3371370686180550971271225 : Int) = (131692046720329533663289 : Int) * 1836129267285 * 1836129267285 := by decide +kernel
  have hBridge6 : (q11EdgeS005G027082F04LogY * q11EdgeS005G027082F04LogY) = N3.frac (131692046720329533663289) (3371370686180550971271225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082F04LogY ^ 2) = (q11EdgeS005G027082F04LogY * q11EdgeS005G027082F04LogY) := pow_two q11EdgeS005G027082F04LogY
  have hBridge8 : (q11EdgeS005G027082F04LogY ^ 2) = N3.frac (131692046720329533663289) (3371370686180550971271225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082F04LogH1 = N3.frac (377311681689657974802051719380199611756145789443622625315229369205631884568345629054704862777049143) (1105284910661326222838621756707674500518546610077543994258091197351485645424710923132768597364453125) := by simp only [q11EdgeS005G027082F04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G027082F04LogH2 = N3.frac (67455691950387345820572990684024519771007897060788587330705839778606527712) (327844373563534509170232276459086175805534636507948316552928866450128078125) := by simp only [q11EdgeS005G027082F04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3371370686180550971271225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (327844373563534509170232276459086175805534636507948316552928866450128078125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1105284910661326222838621756707674500518546610077543994258091197351485645424710923132768597364453125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (131692046720329533663289 : Int) * (67455691950387345820572990684024519771007897060788587330705839778606527712 : Int) * (1105284910661326222838621756707674500518546610077543994258091197351485645424710923132768597364453125 : Int) = (8883378135882567189177800477641444916630252751107960562532303421803336093441988010448663655564768 : Int) * 3371370686180550971271225 * 327844373563534509170232276459086175805534636507948316552928866450128078125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G027082F04LogY ^ 2) * q11EdgeS005G027082F04LogH2) = N3.frac (8883378135882567189177800477641444916630252751107960562532303421803336093441988010448663655564768) (1105284910661326222838621756707674500518546610077543994258091197351485645424710923132768597364453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1105284910661326222838621756707674500518546610077543994258091197351485645424710923132768597364453125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1105284910661326222838621756707674500518546610077543994258091197351485645424710923132768597364453125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1105284910661326222838621756707674500518546610077543994258091197351485645424710923132768597364453125 + (8883378135882567189177800477641444916630252751107960562532303421803336093441988010448663655564768 : Int) * 3) * (1105284910661326222838621756707674500518546610077543994258091197351485645424710923132768597364453125 : Int) = (377311681689657974802051719380199611756145789443622625315229369205631884568345629054704862777049143 : Int) * 3 * 1105284910661326222838621756707674500518546610077543994258091197351485645424710923132768597364453125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G027082F04LogY ^ 2) * q11EdgeS005G027082F04LogH2)) = N3.frac (377311681689657974802051719380199611756145789443622625315229369205631884568345629054704862777049143) (1105284910661326222838621756707674500518546610077543994258091197351485645424710923132768597364453125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1105284910661326222838621756707674500518546610077543994258091197351485645424710923132768597364453125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1105284910661326222838621756707674500518546610077543994258091197351485645424710923132768597364453125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (377311681689657974802051719380199611756145789443622625315229369205631884568345629054704862777049143 : Int) * 1105284910661326222838621756707674500518546610077543994258091197351485645424710923132768597364453125 = (377311681689657974802051719380199611756145789443622625315229369205631884568345629054704862777049143 : Int) * 1105284910661326222838621756707674500518546610077543994258091197351485645424710923132768597364453125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G027082F04LogY ^ 2) * q11EdgeS005G027082F04LogH2)) = q11EdgeS005G027082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G027082F04LogY ^ 2) 1 4 q11EdgeS005G027082F04LogH2 q11EdgeS005G027082F04LogH1 q11EdgeS005G027082F04LogH2_exact hBridge32
theorem q11EdgeS005G027082F04LogH0_exact : hsum (q11EdgeS005G027082F04LogY ^ 2) 0 6 = q11EdgeS005G027082F04LogH0 := by
  have hBridge1 : q11EdgeS005G027082F04LogY = N3.frac (-362893988267) (1836129267285) := by simp only [q11EdgeS005G027082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1836129267285 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1836129267285 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3371370686180550971271225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-362893988267 : Int) * (-362893988267 : Int) * (3371370686180550971271225 : Int) = (131692046720329533663289 : Int) * 1836129267285 * 1836129267285 := by decide +kernel
  have hBridge6 : (q11EdgeS005G027082F04LogY * q11EdgeS005G027082F04LogY) = N3.frac (131692046720329533663289) (3371370686180550971271225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082F04LogY ^ 2) = (q11EdgeS005G027082F04LogY * q11EdgeS005G027082F04LogY) := pow_two q11EdgeS005G027082F04LogY
  have hBridge8 : (q11EdgeS005G027082F04LogY ^ 2) = N3.frac (131692046720329533663289) (3371370686180550971271225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082F04LogH0 = N3.frac (3776014095294484909171686004659606991214658231488881511330099889488041418097806405026897103870378109036542569444674541839452) (3726325147681284365712564700781471421542621420723706619478482738842238203665674572849465293922099076345238965422908173828125) := by simp only [q11EdgeS005G027082F04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G027082F04LogH1 = N3.frac (377311681689657974802051719380199611756145789443622625315229369205631884568345629054704862777049143) (1105284910661326222838621756707674500518546610077543994258091197351485645424710923132768597364453125) := by simp only [q11EdgeS005G027082F04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3371370686180550971271225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1105284910661326222838621756707674500518546610077543994258091197351485645424710923132768597364453125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3726325147681284365712564700781471421542621420723706619478482738842238203665674572849465293922099076345238965422908173828125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (131692046720329533663289 : Int) * (377311681689657974802051719380199611756145789443622625315229369205631884568345629054704862777049143 : Int) * (3726325147681284365712564700781471421542621420723706619478482738842238203665674572849465293922099076345238965422908173828125 : Int) = (49688947613200543459121303878135569672036810765174891851617150645803214432131832177431809948279032691303604021766368011327 : Int) * 3371370686180550971271225 * 1105284910661326222838621756707674500518546610077543994258091197351485645424710923132768597364453125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G027082F04LogY ^ 2) * q11EdgeS005G027082F04LogH1) = N3.frac (49688947613200543459121303878135569672036810765174891851617150645803214432131832177431809948279032691303604021766368011327) (3726325147681284365712564700781471421542621420723706619478482738842238203665674572849465293922099076345238965422908173828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3726325147681284365712564700781471421542621420723706619478482738842238203665674572849465293922099076345238965422908173828125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (3726325147681284365712564700781471421542621420723706619478482738842238203665674572849465293922099076345238965422908173828125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3726325147681284365712564700781471421542621420723706619478482738842238203665674572849465293922099076345238965422908173828125 + (49688947613200543459121303878135569672036810765174891851617150645803214432131832177431809948279032691303604021766368011327 : Int) * 1) * (3726325147681284365712564700781471421542621420723706619478482738842238203665674572849465293922099076345238965422908173828125 : Int) = (3776014095294484909171686004659606991214658231488881511330099889488041418097806405026897103870378109036542569444674541839452 : Int) * 1 * 3726325147681284365712564700781471421542621420723706619478482738842238203665674572849465293922099076345238965422908173828125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G027082F04LogY ^ 2) * q11EdgeS005G027082F04LogH1)) = N3.frac (3776014095294484909171686004659606991214658231488881511330099889488041418097806405026897103870378109036542569444674541839452) (3726325147681284365712564700781471421542621420723706619478482738842238203665674572849465293922099076345238965422908173828125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3726325147681284365712564700781471421542621420723706619478482738842238203665674572849465293922099076345238965422908173828125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3726325147681284365712564700781471421542621420723706619478482738842238203665674572849465293922099076345238965422908173828125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3776014095294484909171686004659606991214658231488881511330099889488041418097806405026897103870378109036542569444674541839452 : Int) * 3726325147681284365712564700781471421542621420723706619478482738842238203665674572849465293922099076345238965422908173828125 = (3776014095294484909171686004659606991214658231488881511330099889488041418097806405026897103870378109036542569444674541839452 : Int) * 3726325147681284365712564700781471421542621420723706619478482738842238203665674572849465293922099076345238965422908173828125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G027082F04LogY ^ 2) * q11EdgeS005G027082F04LogH1)) = q11EdgeS005G027082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G027082F04LogY ^ 2) 0 5 q11EdgeS005G027082F04LogH1 q11EdgeS005G027082F04LogH0 q11EdgeS005G027082F04LogH1_exact hBridge32
theorem q11EdgeS005G027082F04LogP0_exact : (q11EdgeS005G027082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G027082F04LogP0 := by
  have hBridge1 : q11EdgeS005G027082F04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G027082F04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G027082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G027082F04LogP1_exact : (q11EdgeS005G027082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G027082F04LogP1 := by
  have hBridge1 : q11EdgeS005G027082F04LogP1 = N3.frac (131692046720329533663289) (3371370686180550971271225) := by simp only [q11EdgeS005G027082F04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G027082F04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G027082F04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G027082F04LogY = N3.frac (-362893988267) (1836129267285) := by simp only [q11EdgeS005G027082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1836129267285 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1836129267285 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3371370686180550971271225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-362893988267 : Int) * (-362893988267 : Int) * (3371370686180550971271225 : Int) = (131692046720329533663289 : Int) * 1836129267285 * 1836129267285 := by decide +kernel
  have hBridge8 : (q11EdgeS005G027082F04LogY * q11EdgeS005G027082F04LogY) = N3.frac (131692046720329533663289) (3371370686180550971271225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082F04LogY ^ 2) = (q11EdgeS005G027082F04LogY * q11EdgeS005G027082F04LogY) := pow_two q11EdgeS005G027082F04LogY
  have hBridge10 : (q11EdgeS005G027082F04LogY ^ 2) = N3.frac (131692046720329533663289) (3371370686180550971271225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3371370686180550971271225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3371370686180550971271225 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (131692046720329533663289 : Int) * (3371370686180550971271225 : Int) = (131692046720329533663289 : Int) * 1 * 3371370686180550971271225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G027082F04LogP0 * (q11EdgeS005G027082F04LogY ^ 2)) = N3.frac (131692046720329533663289) (3371370686180550971271225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3371370686180550971271225 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3371370686180550971271225 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (131692046720329533663289 : Int) * 3371370686180550971271225 = (131692046720329533663289 : Int) * 3371370686180550971271225 := by decide +kernel
  have hBridge19 : (q11EdgeS005G027082F04LogP0 * (q11EdgeS005G027082F04LogY ^ 2)) = q11EdgeS005G027082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082F04LogY ^ 2) 0 q11EdgeS005G027082F04LogP0 q11EdgeS005G027082F04LogP1 q11EdgeS005G027082F04LogP0_exact hBridge19
theorem q11EdgeS005G027082F04LogP2_exact : (q11EdgeS005G027082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G027082F04LogP2 := by
  have hBridge1 : q11EdgeS005G027082F04LogP2 = N3.frac (17342795169389456683563444066159400668026297521) (11366140303637519099777870893847682715292513000625) := by simp only [q11EdgeS005G027082F04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G027082F04LogP1 = N3.frac (131692046720329533663289) (3371370686180550971271225) := by simp only [q11EdgeS005G027082F04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G027082F04LogY = N3.frac (-362893988267) (1836129267285) := by simp only [q11EdgeS005G027082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1836129267285 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1836129267285 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3371370686180550971271225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-362893988267 : Int) * (-362893988267 : Int) * (3371370686180550971271225 : Int) = (131692046720329533663289 : Int) * 1836129267285 * 1836129267285 := by decide +kernel
  have hBridge8 : (q11EdgeS005G027082F04LogY * q11EdgeS005G027082F04LogY) = N3.frac (131692046720329533663289) (3371370686180550971271225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082F04LogY ^ 2) = (q11EdgeS005G027082F04LogY * q11EdgeS005G027082F04LogY) := pow_two q11EdgeS005G027082F04LogY
  have hBridge10 : (q11EdgeS005G027082F04LogY ^ 2) = N3.frac (131692046720329533663289) (3371370686180550971271225) := hBridge9.trans hBridge8
  have hInt11 : (3371370686180550971271225 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3371370686180550971271225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (11366140303637519099777870893847682715292513000625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (131692046720329533663289 : Int) * (131692046720329533663289 : Int) * (11366140303637519099777870893847682715292513000625 : Int) = (17342795169389456683563444066159400668026297521 : Int) * 3371370686180550971271225 * 3371370686180550971271225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G027082F04LogP1 * (q11EdgeS005G027082F04LogY ^ 2)) = N3.frac (17342795169389456683563444066159400668026297521) (11366140303637519099777870893847682715292513000625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11366140303637519099777870893847682715292513000625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (11366140303637519099777870893847682715292513000625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (17342795169389456683563444066159400668026297521 : Int) * 11366140303637519099777870893847682715292513000625 = (17342795169389456683563444066159400668026297521 : Int) * 11366140303637519099777870893847682715292513000625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G027082F04LogP1 * (q11EdgeS005G027082F04LogY ^ 2)) = q11EdgeS005G027082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082F04LogY ^ 2) 1 q11EdgeS005G027082F04LogP1 q11EdgeS005G027082F04LogP2 q11EdgeS005G027082F04LogP1_exact hBridge19
theorem q11EdgeS005G027082F04LogP3_exact : (q11EdgeS005G027082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G027082F04LogP3 := by
  have hBridge1 : q11EdgeS005G027082F04LogP3 = N3.frac (2283908191708341678271093012983238610338485340303291600715482549406569) (38319472234698838734182993352360721847400152319110842194498179195469515625) := by simp only [q11EdgeS005G027082F04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G027082F04LogP2 = N3.frac (17342795169389456683563444066159400668026297521) (11366140303637519099777870893847682715292513000625) := by simp only [q11EdgeS005G027082F04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G027082F04LogY = N3.frac (-362893988267) (1836129267285) := by simp only [q11EdgeS005G027082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1836129267285 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1836129267285 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3371370686180550971271225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-362893988267 : Int) * (-362893988267 : Int) * (3371370686180550971271225 : Int) = (131692046720329533663289 : Int) * 1836129267285 * 1836129267285 := by decide +kernel
  have hBridge8 : (q11EdgeS005G027082F04LogY * q11EdgeS005G027082F04LogY) = N3.frac (131692046720329533663289) (3371370686180550971271225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082F04LogY ^ 2) = (q11EdgeS005G027082F04LogY * q11EdgeS005G027082F04LogY) := pow_two q11EdgeS005G027082F04LogY
  have hBridge10 : (q11EdgeS005G027082F04LogY ^ 2) = N3.frac (131692046720329533663289) (3371370686180550971271225) := hBridge9.trans hBridge8
  have hInt11 : (11366140303637519099777870893847682715292513000625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3371370686180550971271225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (38319472234698838734182993352360721847400152319110842194498179195469515625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (17342795169389456683563444066159400668026297521 : Int) * (131692046720329533663289 : Int) * (38319472234698838734182993352360721847400152319110842194498179195469515625 : Int) = (2283908191708341678271093012983238610338485340303291600715482549406569 : Int) * 11366140303637519099777870893847682715292513000625 * 3371370686180550971271225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G027082F04LogP2 * (q11EdgeS005G027082F04LogY ^ 2)) = N3.frac (2283908191708341678271093012983238610338485340303291600715482549406569) (38319472234698838734182993352360721847400152319110842194498179195469515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (38319472234698838734182993352360721847400152319110842194498179195469515625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (38319472234698838734182993352360721847400152319110842194498179195469515625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2283908191708341678271093012983238610338485340303291600715482549406569 : Int) * 38319472234698838734182993352360721847400152319110842194498179195469515625 = (2283908191708341678271093012983238610338485340303291600715482549406569 : Int) * 38319472234698838734182993352360721847400152319110842194498179195469515625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G027082F04LogP2 * (q11EdgeS005G027082F04LogY ^ 2)) = q11EdgeS005G027082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082F04LogY ^ 2) 2 q11EdgeS005G027082F04LogP2 q11EdgeS005G027082F04LogP3 q11EdgeS005G027082F04LogP2_exact hBridge19
theorem q11EdgeS005G027082F04LogP4_exact : (q11EdgeS005G027082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G027082F04LogP4 := by
  have hBridge1 : q11EdgeS005G027082F04LogP4 = N3.frac (300772544287398273541629395419554177182206105506876203153656680799283150680828979615610745441) (129189145401973194877241504030767149411258694684388259069127542547576244270420757249284641250390625) := by simp only [q11EdgeS005G027082F04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G027082F04LogP3 = N3.frac (2283908191708341678271093012983238610338485340303291600715482549406569) (38319472234698838734182993352360721847400152319110842194498179195469515625) := by simp only [q11EdgeS005G027082F04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G027082F04LogY = N3.frac (-362893988267) (1836129267285) := by simp only [q11EdgeS005G027082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1836129267285 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1836129267285 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3371370686180550971271225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-362893988267 : Int) * (-362893988267 : Int) * (3371370686180550971271225 : Int) = (131692046720329533663289 : Int) * 1836129267285 * 1836129267285 := by decide +kernel
  have hBridge8 : (q11EdgeS005G027082F04LogY * q11EdgeS005G027082F04LogY) = N3.frac (131692046720329533663289) (3371370686180550971271225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082F04LogY ^ 2) = (q11EdgeS005G027082F04LogY * q11EdgeS005G027082F04LogY) := pow_two q11EdgeS005G027082F04LogY
  have hBridge10 : (q11EdgeS005G027082F04LogY ^ 2) = N3.frac (131692046720329533663289) (3371370686180550971271225) := hBridge9.trans hBridge8
  have hInt11 : (38319472234698838734182993352360721847400152319110842194498179195469515625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3371370686180550971271225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (129189145401973194877241504030767149411258694684388259069127542547576244270420757249284641250390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2283908191708341678271093012983238610338485340303291600715482549406569 : Int) * (131692046720329533663289 : Int) * (129189145401973194877241504030767149411258694684388259069127542547576244270420757249284641250390625 : Int) = (300772544287398273541629395419554177182206105506876203153656680799283150680828979615610745441 : Int) * 38319472234698838734182993352360721847400152319110842194498179195469515625 * 3371370686180550971271225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G027082F04LogP3 * (q11EdgeS005G027082F04LogY ^ 2)) = N3.frac (300772544287398273541629395419554177182206105506876203153656680799283150680828979615610745441) (129189145401973194877241504030767149411258694684388259069127542547576244270420757249284641250390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (129189145401973194877241504030767149411258694684388259069127542547576244270420757249284641250390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (129189145401973194877241504030767149411258694684388259069127542547576244270420757249284641250390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (300772544287398273541629395419554177182206105506876203153656680799283150680828979615610745441 : Int) * 129189145401973194877241504030767149411258694684388259069127542547576244270420757249284641250390625 = (300772544287398273541629395419554177182206105506876203153656680799283150680828979615610745441 : Int) * 129189145401973194877241504030767149411258694684388259069127542547576244270420757249284641250390625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G027082F04LogP3 * (q11EdgeS005G027082F04LogY ^ 2)) = q11EdgeS005G027082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082F04LogY ^ 2) 3 q11EdgeS005G027082F04LogP3 q11EdgeS005G027082F04LogP4 q11EdgeS005G027082F04LogP3_exact hBridge19
theorem q11EdgeS005G027082F04LogP5_exact : (q11EdgeS005G027082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G027082F04LogP5 := by
  have hBridge1 : q11EdgeS005G027082F04LogP5 = N3.frac (39609351954488437224827377549636389921764856404190844780541869898063567482548146117037965278026243119556244785815449) (435544497780929341446923146844587568751734971253420254224757722721820049779104820203184255133751840092300658296184072265625) := by simp only [q11EdgeS005G027082F04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G027082F04LogP4 = N3.frac (300772544287398273541629395419554177182206105506876203153656680799283150680828979615610745441) (129189145401973194877241504030767149411258694684388259069127542547576244270420757249284641250390625) := by simp only [q11EdgeS005G027082F04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G027082F04LogY = N3.frac (-362893988267) (1836129267285) := by simp only [q11EdgeS005G027082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1836129267285 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1836129267285 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3371370686180550971271225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-362893988267 : Int) * (-362893988267 : Int) * (3371370686180550971271225 : Int) = (131692046720329533663289 : Int) * 1836129267285 * 1836129267285 := by decide +kernel
  have hBridge8 : (q11EdgeS005G027082F04LogY * q11EdgeS005G027082F04LogY) = N3.frac (131692046720329533663289) (3371370686180550971271225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082F04LogY ^ 2) = (q11EdgeS005G027082F04LogY * q11EdgeS005G027082F04LogY) := pow_two q11EdgeS005G027082F04LogY
  have hBridge10 : (q11EdgeS005G027082F04LogY ^ 2) = N3.frac (131692046720329533663289) (3371370686180550971271225) := hBridge9.trans hBridge8
  have hInt11 : (129189145401973194877241504030767149411258694684388259069127542547576244270420757249284641250390625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3371370686180550971271225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (435544497780929341446923146844587568751734971253420254224757722721820049779104820203184255133751840092300658296184072265625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (300772544287398273541629395419554177182206105506876203153656680799283150680828979615610745441 : Int) * (131692046720329533663289 : Int) * (435544497780929341446923146844587568751734971253420254224757722721820049779104820203184255133751840092300658296184072265625 : Int) = (39609351954488437224827377549636389921764856404190844780541869898063567482548146117037965278026243119556244785815449 : Int) * 129189145401973194877241504030767149411258694684388259069127542547576244270420757249284641250390625 * 3371370686180550971271225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G027082F04LogP4 * (q11EdgeS005G027082F04LogY ^ 2)) = N3.frac (39609351954488437224827377549636389921764856404190844780541869898063567482548146117037965278026243119556244785815449) (435544497780929341446923146844587568751734971253420254224757722721820049779104820203184255133751840092300658296184072265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (435544497780929341446923146844587568751734971253420254224757722721820049779104820203184255133751840092300658296184072265625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (435544497780929341446923146844587568751734971253420254224757722721820049779104820203184255133751840092300658296184072265625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (39609351954488437224827377549636389921764856404190844780541869898063567482548146117037965278026243119556244785815449 : Int) * 435544497780929341446923146844587568751734971253420254224757722721820049779104820203184255133751840092300658296184072265625 = (39609351954488437224827377549636389921764856404190844780541869898063567482548146117037965278026243119556244785815449 : Int) * 435544497780929341446923146844587568751734971253420254224757722721820049779104820203184255133751840092300658296184072265625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G027082F04LogP4 * (q11EdgeS005G027082F04LogY ^ 2)) = q11EdgeS005G027082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082F04LogY ^ 2) 4 q11EdgeS005G027082F04LogP4 q11EdgeS005G027082F04LogP5 q11EdgeS005G027082F04LogP4_exact hBridge19
theorem q11EdgeS005G027082F04LogP6_exact : (q11EdgeS005G027082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G027082F04LogP6 := by
  have hBridge1 : q11EdgeS005G027082F04LogP6 = N3.frac (5216236628152467203561820034926484659213785370435652307878320138664356514095558167494262461573832959922638307272030003546123450094060351761) (1468381952345855213697626216457981006808716495860411992661167273386016015921618052374427315414479002301661252878611143204783216357425288672119140625) := by simp only [q11EdgeS005G027082F04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G027082F04LogP5 = N3.frac (39609351954488437224827377549636389921764856404190844780541869898063567482548146117037965278026243119556244785815449) (435544497780929341446923146844587568751734971253420254224757722721820049779104820203184255133751840092300658296184072265625) := by simp only [q11EdgeS005G027082F04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G027082F04LogY = N3.frac (-362893988267) (1836129267285) := by simp only [q11EdgeS005G027082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1836129267285 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1836129267285 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3371370686180550971271225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-362893988267 : Int) * (-362893988267 : Int) * (3371370686180550971271225 : Int) = (131692046720329533663289 : Int) * 1836129267285 * 1836129267285 := by decide +kernel
  have hBridge8 : (q11EdgeS005G027082F04LogY * q11EdgeS005G027082F04LogY) = N3.frac (131692046720329533663289) (3371370686180550971271225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082F04LogY ^ 2) = (q11EdgeS005G027082F04LogY * q11EdgeS005G027082F04LogY) := pow_two q11EdgeS005G027082F04LogY
  have hBridge10 : (q11EdgeS005G027082F04LogY ^ 2) = N3.frac (131692046720329533663289) (3371370686180550971271225) := hBridge9.trans hBridge8
  have hInt11 : (435544497780929341446923146844587568751734971253420254224757722721820049779104820203184255133751840092300658296184072265625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3371370686180550971271225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1468381952345855213697626216457981006808716495860411992661167273386016015921618052374427315414479002301661252878611143204783216357425288672119140625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (39609351954488437224827377549636389921764856404190844780541869898063567482548146117037965278026243119556244785815449 : Int) * (131692046720329533663289 : Int) * (1468381952345855213697626216457981006808716495860411992661167273386016015921618052374427315414479002301661252878611143204783216357425288672119140625 : Int) = (5216236628152467203561820034926484659213785370435652307878320138664356514095558167494262461573832959922638307272030003546123450094060351761 : Int) * 435544497780929341446923146844587568751734971253420254224757722721820049779104820203184255133751840092300658296184072265625 * 3371370686180550971271225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G027082F04LogP5 * (q11EdgeS005G027082F04LogY ^ 2)) = N3.frac (5216236628152467203561820034926484659213785370435652307878320138664356514095558167494262461573832959922638307272030003546123450094060351761) (1468381952345855213697626216457981006808716495860411992661167273386016015921618052374427315414479002301661252878611143204783216357425288672119140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1468381952345855213697626216457981006808716495860411992661167273386016015921618052374427315414479002301661252878611143204783216357425288672119140625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1468381952345855213697626216457981006808716495860411992661167273386016015921618052374427315414479002301661252878611143204783216357425288672119140625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5216236628152467203561820034926484659213785370435652307878320138664356514095558167494262461573832959922638307272030003546123450094060351761 : Int) * 1468381952345855213697626216457981006808716495860411992661167273386016015921618052374427315414479002301661252878611143204783216357425288672119140625 = (5216236628152467203561820034926484659213785370435652307878320138664356514095558167494262461573832959922638307272030003546123450094060351761 : Int) * 1468381952345855213697626216457981006808716495860411992661167273386016015921618052374427315414479002301661252878611143204783216357425288672119140625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G027082F04LogP5 * (q11EdgeS005G027082F04LogY ^ 2)) = q11EdgeS005G027082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082F04LogY ^ 2) 5 q11EdgeS005G027082F04LogP5 q11EdgeS005G027082F04LogP6 q11EdgeS005G027082F04LogP5_exact hBridge19
def q11EdgeS005G027082F04LogPositive : QI := ⟨((1685102431575 : Rat) / 549755813888), ((1685102433183 : Rat) / 549755813888)⟩
theorem q11EdgeS005G027082F04LogPositive_exact : logPos q11EdgeS005G027082F04LogArgument q11EdgeS005G027082F04LogK = q11EdgeS005G027082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G027082F04LogArgument q11EdgeS005G027082F04LogK q11EdgeS005G027082F04LogDown q11EdgeS005G027082F04LogUp q11EdgeS005G027082F04LogY q11EdgeS005G027082F04LogH0 q11EdgeS005G027082F04LogP6 q11EdgeS005G027082F04LogPositive
    q11EdgeS005G027082F04LogDown_exact q11EdgeS005G027082F04LogUp_exact q11EdgeS005G027082F04LogY_exact q11EdgeS005G027082F04LogH0_exact q11EdgeS005G027082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G027082F04LogDown = N3.frac (736617639509) (1099511627776) := by simp only [q11EdgeS005G027082F04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G027082F04LogUp = N3.frac (368308819755) (549755813888) := by simp only [q11EdgeS005G027082F04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G027082F04LogY = N3.frac (-362893988267) (1836129267285) := by simp only [q11EdgeS005G027082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G027082F04LogH0 = N3.frac (3776014095294484909171686004659606991214658231488881511330099889488041418097806405026897103870378109036542569444674541839452) (3726325147681284365712564700781471421542621420723706619478482738842238203665674572849465293922099076345238965422908173828125) := by simp only [q11EdgeS005G027082F04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G027082F04LogP6 = N3.frac (5216236628152467203561820034926484659213785370435652307878320138664356514095558167494262461573832959922638307272030003546123450094060351761) (1468381952345855213697626216457981006808716495860411992661167273386016015921618052374427315414479002301661252878611143204783216357425288672119140625) := by simp only [q11EdgeS005G027082F04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (736617639509 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G027082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1836129267285 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-362893988267 : Int) * 1 < (0 : Int) * 1836129267285 := by decide +kernel
  have hBridge16 : q11EdgeS005G027082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G027082F04LogY) = N3.frac (362893988267) (1836129267285) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-362893988267) (1836129267285))
  have hInt18 : (1836129267285 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (3726325147681284365712564700781471421542621420723706619478482738842238203665674572849465293922099076345238965422908173828125 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (6842014663077706079123537400964038388141220833631565149652330820093918842106089654551344064733220940918958897280195835364872569775390625 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-362893988267 : Int) * (3776014095294484909171686004659606991214658231488881511330099889488041418097806405026897103870378109036542569444674541839452 : Int) * (6842014663077706079123537400964038388141220833631565149652330820093918842106089654551344064733220940918958897280195835364872569775390625 : Int) = (-1370292814793823426538758381663551526798683356336341137113578496859811299015995399004268247431353273789560725870301755891919694685709684 : Int) * 1836129267285 * 3726325147681284365712564700781471421542621420723706619478482738842238203665674572849465293922099076345238965422908173828125 := by decide +kernel
  have hBridge22 : (q11EdgeS005G027082F04LogY * q11EdgeS005G027082F04LogH0) = N3.frac (-1370292814793823426538758381663551526798683356336341137113578496859811299015995399004268247431353273789560725870301755891919694685709684) (6842014663077706079123537400964038388141220833631565149652330820093918842106089654551344064733220940918958897280195835364872569775390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (6842014663077706079123537400964038388141220833631565149652330820093918842106089654551344064733220940918958897280195835364872569775390625 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (6842014663077706079123537400964038388141220833631565149652330820093918842106089654551344064733220940918958897280195835364872569775390625 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-1370292814793823426538758381663551526798683356336341137113578496859811299015995399004268247431353273789560725870301755891919694685709684 : Int) * (6842014663077706079123537400964038388141220833631565149652330820093918842106089654551344064733220940918958897280195835364872569775390625 : Int) = (-2740585629587646853077516763327103053597366712672682274227156993719622598031990798008536494862706547579121451740603511783839389371419368 : Int) * 1 * 6842014663077706079123537400964038388141220833631565149652330820093918842106089654551344064733220940918958897280195835364872569775390625 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G027082F04LogY * q11EdgeS005G027082F04LogH0)) = N3.frac (-2740585629587646853077516763327103053597366712672682274227156993719622598031990798008536494862706547579121451740603511783839389371419368) (6842014663077706079123537400964038388141220833631565149652330820093918842106089654551344064733220940918958897280195835364872569775390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1836129267285 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1468381952345855213697626216457981006808716495860411992661167273386016015921618052374427315414479002301661252878611143204783216357425288672119140625 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2696139078255312920433319520368799474022135215695471007723175862955086868279435448497885981123476916576167104786279375421034813757624921958667728284005126953125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (362893988267 : Int) * (5216236628152467203561820034926484659213785370435652307878320138664356514095558167494262461573832959922638307272030003546123450094060351761 : Int) * (2696139078255312920433319520368799474022135215695471007723175862955086868279435448497885981123476916576167104786279375421034813757624921958667728284005126953125 : Int) = (1892940913734657075256465420363777254128282921663531857293686580064132805877298505751478902520193076512383787106860796884138891691767497338346226788187 : Int) * 1836129267285 * 1468381952345855213697626216457981006808716495860411992661167273386016015921618052374427315414479002301661252878611143204783216357425288672119140625 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G027082F04LogY) * q11EdgeS005G027082F04LogP6) = N3.frac (1892940913734657075256465420363777254128282921663531857293686580064132805877298505751478902520193076512383787106860796884138891691767497338346226788187) (2696139078255312920433319520368799474022135215695471007723175862955086868279435448497885981123476916576167104786279375421034813757624921958667728284005126953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1836129267285 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1836129267285 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (3371370686180550971271225 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-362893988267 : Int) * (-362893988267 : Int) * (3371370686180550971271225 : Int) = (131692046720329533663289 : Int) * 1836129267285 * 1836129267285 := by decide +kernel
  have hBridge37 : (q11EdgeS005G027082F04LogY * q11EdgeS005G027082F04LogY) = N3.frac (131692046720329533663289) (3371370686180550971271225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G027082F04LogY ^ 2) = (q11EdgeS005G027082F04LogY * q11EdgeS005G027082F04LogY) := pow_two q11EdgeS005G027082F04LogY
  have hBridge39 : (q11EdgeS005G027082F04LogY ^ 2) = N3.frac (131692046720329533663289) (3371370686180550971271225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (3371370686180550971271225 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (3371370686180550971271225 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 3371370686180550971271225 - (131692046720329533663289 : Int) * 1) * (3371370686180550971271225 : Int) = (3239678639460221437607936 : Int) * 1 * 3371370686180550971271225 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G027082F04LogY ^ 2)) = N3.frac (3239678639460221437607936) (3371370686180550971271225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2696139078255312920433319520368799474022135215695471007723175862955086868279435448497885981123476916576167104786279375421034813757624921958667728284005126953125 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (3371370686180550971271225 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (2590822841475561218886993629684195639144812887561500002284168214854511454549543799692213278564524544513040497953138282361216412387728080519621613977600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (3239678639460221437607936 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1892940913734657075256465420363777254128282921663531857293686580064132805877298505751478902520193076512383787106860796884138891691767497338346226788187 : Int) * 3371370686180550971271225 * (2590822841475561218886993629684195639144812887561500002284168214854511454549543799692213278564524544513040497953138282361216412387728080519621613977600000000000 : Int) = (1892940913734657075256465420363777254128282921663531857293686580064132805877298505751478902520193076512383787106860796884138891691767497338346226788187 : Int) * 2696139078255312920433319520368799474022135215695471007723175862955086868279435448497885981123476916576167104786279375421034813757624921958667728284005126953125 * (3239678639460221437607936 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G027082F04LogY) * q11EdgeS005G027082F04LogP6) / ((1 : Rat) - (q11EdgeS005G027082F04LogY ^ 2))) = N3.frac (1892940913734657075256465420363777254128282921663531857293686580064132805877298505751478902520193076512383787106860796884138891691767497338346226788187) (2590822841475561218886993629684195639144812887561500002284168214854511454549543799692213278564524544513040497953138282361216412387728080519621613977600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (2590822841475561218886993629684195639144812887561500002284168214854511454549543799692213278564524544513040497953138282361216412387728080519621613977600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (1295411420737780609443496814842097819572406443780750001142084107427255727274771899846106639282262272256520248976569141180608206193864040259810806988800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (1892940913734657075256465420363777254128282921663531857293686580064132805877298505751478902520193076512383787106860796884138891691767497338346226788187 : Int) * (1295411420737780609443496814842097819572406443780750001142084107427255727274771899846106639282262272256520248976569141180608206193864040259810806988800000000000 : Int) = (1892940913734657075256465420363777254128282921663531857293686580064132805877298505751478902520193076512383787106860796884138891691767497338346226788187 : Int) * 1 * 2590822841475561218886993629684195639144812887561500002284168214854511454549543799692213278564524544513040497953138282361216412387728080519621613977600000000000 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G027082F04LogY) * q11EdgeS005G027082F04LogP6) / ((1 : Rat) - (q11EdgeS005G027082F04LogY ^ 2)))) = N3.frac (1892940913734657075256465420363777254128282921663531857293686580064132805877298505751478902520193076512383787106860796884138891691767497338346226788187) (1295411420737780609443496814842097819572406443780750001142084107427255727274771899846106639282262272256520248976569141180608206193864040259810806988800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS005G027082F04LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS005G027082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS005G027082F04LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G027082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((368308819755 : Int) * 1099511627776 - (736617639509 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G027082F04LogUp - q11EdgeS005G027082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (736617639509 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (736617639509 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (736617639509 : Int) = (1 : Int) * 1099511627776 * (736617639509 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G027082F04LogUp - q11EdgeS005G027082F04LogDown) / q11EdgeS005G027082F04LogDown) = N3.frac (1) (736617639509) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (6842014663077706079123537400964038388141220833631565149652330820093918842106089654551344064733220940918958897280195835364872569775390625 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (1295411420737780609443496814842097819572406443780750001142084107427255727274771899846106639282262272256520248976569141180608206193864040259810806988800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (19949335879361821385429850948568306421415059234223550017588095254379738200031487257630042244946838992750411834239164774181366375385506220001086427627520000000000 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-2740585629587646853077516763327103053597366712672682274227156993719622598031990798008536494862706547579121451740603511783839389371419368 : Int) * 1295411420737780609443496814842097819572406443780750001142084107427255727274771899846106639282262272256520248976569141180608206193864040259810806988800000000000 - (1892940913734657075256465420363777254128282921663531857293686580064132805877298505751478902520193076512383787106860796884138891691767497338346226788187 : Int) * 6842014663077706079123537400964038388141220833631565149652330820093918842106089654551344064733220940918958897280195835364872569775390625) * (19949335879361821385429850948568306421415059234223550017588095254379738200031487257630042244946838992750411834239164774181366375385506220001086427627520000000000 : Int) = (-7990755080559358003388270677066050855878394004164686884923846283002566994799901875936034263134251960276436625741666493014679332146993279635835193969277411352083 : Int) * 6842014663077706079123537400964038388141220833631565149652330820093918842106089654551344064733220940918958897280195835364872569775390625 * 1295411420737780609443496814842097819572406443780750001142084107427255727274771899846106639282262272256520248976569141180608206193864040259810806988800000000000 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G027082F04LogY * q11EdgeS005G027082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G027082F04LogY) * q11EdgeS005G027082F04LogP6) / ((1 : Rat) - (q11EdgeS005G027082F04LogY ^ 2))))) = N3.frac (-7990755080559358003388270677066050855878394004164686884923846283002566994799901875936034263134251960276436625741666493014679332146993279635835193969277411352083) (19949335879361821385429850948568306421415059234223550017588095254379738200031487257630042244946838992750411834239164774181366375385506220001086427627520000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G027082F04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (19949335879361821385429850948568306421415059234223550017588095254379738200031487257630042244946838992750411834239164774181366375385506220001086427627520000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (194817733196892786967088388169612367396631437834214355640508742718552130859682492750293381298308974538578240568741843497864906009624084179698109644800000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-7990755080559358003388270677066050855878394004164686884923846283002566994799901875936034263134251960276436625741666493014679332146993279635835193969277411352083 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 19949335879361821385429850948568306421415059234223550017588095254379738200031487257630042244946838992750411834239164774181366375385506220001086427627520000000000) * (194817733196892786967088388169612367396631437834214355640508742718552130859682492750293381298308974538578240568741843497864906009624084179698109644800000000000000000000 : Int) = (597152094858941999215315185428146580427164668418017536386037996137242508437473279271341610564222026594005866509027401589523568333716724671880989671294946773302454278533 : Int) * 19949335879361821385429850948568306421415059234223550017588095254379738200031487257630042244946838992750411834239164774181366375385506220001086427627520000000000 * 200000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G027082F04LogY * q11EdgeS005G027082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G027082F04LogY) * q11EdgeS005G027082F04LogP6) / ((1 : Rat) - (q11EdgeS005G027082F04LogY ^ 2))))) + ((q11EdgeS005G027082F04LogK : Rat) * L2.lo)) = N3.frac (597152094858941999215315185428146580427164668418017536386037996137242508437473279271341610564222026594005866509027401589523568333716724671880989671294946773302454278533) (194817733196892786967088388169612367396631437834214355640508742718552130859682492750293381298308974538578240568741843497864906009624084179698109644800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (6842014663077706079123537400964038388141220833631565149652330820093918842106089654551344064733220940918958897280195835364872569775390625 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (1295411420737780609443496814842097819572406443780750001142084107427255727274771899846106639282262272256520248976569141180608206193864040259810806988800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (99746679396809106927149254742841532107075296171117750087940476271898691000157436288150211224734194963752059171195823870906831876927531100005432138137600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-2740585629587646853077516763327103053597366712672682274227156993719622598031990798008536494862706547579121451740603511783839389371419368 : Int) * 1295411420737780609443496814842097819572406443780750001142084107427255727274771899846106639282262272256520248976569141180608206193864040259810806988800000000000 + (1892940913734657075256465420363777254128282921663531857293686580064132805877298505751478902520193076512383787106860796884138891691767497338346226788187 : Int) * 6842014663077706079123537400964038388141220833631565149652330820093918842106089654551344064733220940918958897280195835364872569775390625) * (99746679396809106927149254742841532107075296171117750087940476271898691000157436288150211224734194963752059171195823870906831876927531100005432138137600000000000 : Int) = (-39953775111283889301804163795834579543370272885067864488435325391785101644123057274576201429943508813272449345801229250616833940577577077646981379741068131379617 : Int) * 6842014663077706079123537400964038388141220833631565149652330820093918842106089654551344064733220940918958897280195835364872569775390625 * 1295411420737780609443496814842097819572406443780750001142084107427255727274771899846106639282262272256520248976569141180608206193864040259810806988800000000000 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G027082F04LogY * q11EdgeS005G027082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G027082F04LogY) * q11EdgeS005G027082F04LogP6) / ((1 : Rat) - (q11EdgeS005G027082F04LogY ^ 2))))) = N3.frac (-39953775111283889301804163795834579543370272885067864488435325391785101644123057274576201429943508813272449345801229250616833940577577077646981379741068131379617) (99746679396809106927149254742841532107075296171117750087940476271898691000157436288150211224734194963752059171195823870906831876927531100005432138137600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (99746679396809106927149254742841532107075296171117750087940476271898691000157436288150211224734194963752059171195823870906831876927531100005432138137600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (736617639509 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (99746679396809106927149254742841532107075296171117750087940476271898691000157436288150211224734194963752059171195823870906831876927531100005432138137600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-39953775111283889301804163795834579543370272885067864488435325391785101644123057274576201429943508813272449345801229250616833940577577077646981379741068131379617 : Int) * 736617639509 + (1 : Int) * 99746679396809106927149254742841532107075296171117750087940476271898691000157436288150211224734194963752059171195823870906831876927531100005432138137600000000000) * (99746679396809106927149254742841532107075296171117750087940476271898691000157436288150211224734194963752059171195823870906831876927531100005432138137600000000000 : Int) = (-39953775111148477557573742877127981740705947532751757798187823125888422752714526755701109162188665860159947064506430663812773790739595509017459445814668131379617 : Int) * 99746679396809106927149254742841532107075296171117750087940476271898691000157436288150211224734194963752059171195823870906831876927531100005432138137600000000000 * 736617639509 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G027082F04LogY * q11EdgeS005G027082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G027082F04LogY) * q11EdgeS005G027082F04LogP6) / ((1 : Rat) - (q11EdgeS005G027082F04LogY ^ 2))))) + ((q11EdgeS005G027082F04LogUp - q11EdgeS005G027082F04LogDown) / q11EdgeS005G027082F04LogDown)) = N3.frac (-39953775111148477557573742877127981740705947532751757798187823125888422752714526755701109162188665860159947064506430663812773790739595509017459445814668131379617) (99746679396809106927149254742841532107075296171117750087940476271898691000157436288150211224734194963752059171195823870906831876927531100005432138137600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G027082F04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (99746679396809106927149254742841532107075296171117750087940476271898691000157436288150211224734194963752059171195823870906831876927531100005432138137600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (194817733196892786967088388169612367396631437834214355640508742718552130859682492750293381298308974538578240568741843497864906009624084179698109644800000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-39953775111148477557573742877127981740705947532751757798187823125888422752714526755701109162188665860159947064506430663812773790739595509017459445814668131379617 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 99746679396809106927149254742841532107075296171117750087940476271898691000157436288150211224734194963752059171195823870906831876927531100005432138137600000000000) * (194817733196892786967088388169612367396631437834214355640508742718552130859682492750293381298308974538578240568741843497864906009624084179698109644800000000000000000000 : Int) = (597152095428567609488491638367963607914121248030880591634019997641109697835373054672393476987041130349207013228413285917803613579520142657264291787342518220335315920507 : Int) * 99746679396809106927149254742841532107075296171117750087940476271898691000157436288150211224734194963752059171195823870906831876927531100005432138137600000000000 * 100000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G027082F04LogY * q11EdgeS005G027082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G027082F04LogY) * q11EdgeS005G027082F04LogP6) / ((1 : Rat) - (q11EdgeS005G027082F04LogY ^ 2))))) + ((q11EdgeS005G027082F04LogUp - q11EdgeS005G027082F04LogDown) / q11EdgeS005G027082F04LogDown)) + ((q11EdgeS005G027082F04LogK : Rat) * L2.hi)) = N3.frac (597152095428567609488491638367963607914121248030880591634019997641109697835373054672393476987041130349207013228413285917803613579520142657264291787342518220335315920507) (194817733196892786967088388169612367396631437834214355640508742718552130859682492750293381298308974538578240568741843497864906009624084179698109644800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (194817733196892786967088388169612367396631437834214355640508742718552130859682492750293381298308974538578240568741843497864906009624084179698109644800000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (3370204863150 : Int) * 194817733196892786967088388169612367396631437834214355640508742718552130859682492750293381298308974538578240568741843497864906009624084179698109644800000000000000000000 ≤ (597152094858941999215315185428146580427164668418017536386037996137242508437473279271341610564222026594005866509027401589523568333716724671880989671294946773302454278533 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (597152094858941999215315185428146580427164668418017536386037996137242508437473279271341610564222026594005866509027401589523568333716724671880989671294946773302454278533 : Int) * 1099511627776 < ((3370204863150 : Int)+1) * 194817733196892786967088388169612367396631437834214355640508742718552130859682492750293381298308974538578240568741843497864906009624084179698109644800000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G027082F04LogY * q11EdgeS005G027082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G027082F04LogY) * q11EdgeS005G027082F04LogP6) / ((1 : Rat) - (q11EdgeS005G027082F04LogY ^ 2))))) + ((q11EdgeS005G027082F04LogK : Rat) * L2.lo))) = N3.frac (3370204863150) 1099511627776 := root129_rdn_cert (3370204863150 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (194817733196892786967088388169612367396631437834214355640508742718552130859682492750293381298308974538578240568741843497864906009624084179698109644800000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((3370204866366 : Int)-1) * 194817733196892786967088388169612367396631437834214355640508742718552130859682492750293381298308974538578240568741843497864906009624084179698109644800000000000000000000 < (597152095428567609488491638367963607914121248030880591634019997641109697835373054672393476987041130349207013228413285917803613579520142657264291787342518220335315920507 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (597152095428567609488491638367963607914121248030880591634019997641109697835373054672393476987041130349207013228413285917803613579520142657264291787342518220335315920507 : Int) * 1099511627776 ≤ (3370204866366 : Int) * 194817733196892786967088388169612367396631437834214355640508742718552130859682492750293381298308974538578240568741843497864906009624084179698109644800000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G027082F04LogY * q11EdgeS005G027082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G027082F04LogY) * q11EdgeS005G027082F04LogP6) / ((1 : Rat) - (q11EdgeS005G027082F04LogY ^ 2))))) + ((q11EdgeS005G027082F04LogUp - q11EdgeS005G027082F04LogDown) / q11EdgeS005G027082F04LogDown)) + ((q11EdgeS005G027082F04LogK : Rat) * L2.hi))) = N3.frac (3370204866366) 1099511627776 := root129_rup_cert (3370204866366 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G027082F04LogPositive.lo = N3.frac (1685102431575) (549755813888) := by simp only [q11EdgeS005G027082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G027082F04LogPositive.hi = N3.frac (1685102433183) (549755813888) := by simp only [q11EdgeS005G027082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (3370204863150 : Int) * 549755813888 = (1685102431575 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G027082F04LogY * q11EdgeS005G027082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G027082F04LogY) * q11EdgeS005G027082F04LogP6) / ((1 : Rat) - (q11EdgeS005G027082F04LogY ^ 2))))) + ((q11EdgeS005G027082F04LogK : Rat) * L2.lo))) = q11EdgeS005G027082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (3370204866366 : Int) * 549755813888 = (1685102433183 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G027082F04LogY * q11EdgeS005G027082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G027082F04LogY) * q11EdgeS005G027082F04LogP6) / ((1 : Rat) - (q11EdgeS005G027082F04LogY ^ 2))))) + ((q11EdgeS005G027082F04LogUp - q11EdgeS005G027082F04LogDown) / q11EdgeS005G027082F04LogDown)) + ((q11EdgeS005G027082F04LogK : Rat) * L2.hi))) = q11EdgeS005G027082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G027082F04LogValue : QI := ⟨((1685102431575 : Rat) / 549755813888), ((1685102433183 : Rat) / 549755813888)⟩
theorem q11EdgeS005G027082F04LogValue_exact : logI q11EdgeS005G027082F04LogArgument = q11EdgeS005G027082F04LogValue := by
  refine q11LogI082_exact q11EdgeS005G027082F04LogArgument q11EdgeS005G027082F04LogK q11EdgeS005G027082F04LogPositive q11EdgeS005G027082F04LogValue q11EdgeS005G027082F04LogK_exact q11EdgeS005G027082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G027082F04LogArgument = N3.frac (4026709496234931474248973741266865285773975321) (187827004613660638359783856482271908025000000) := by simp only [q11EdgeS005G027082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (187827004613660638359783856482271908025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 187827004613660638359783856482271908025000000 < (4026709496234931474248973741266865285773975321 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G027082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G027082F04LogPositive.lo = N3.frac (1685102431575) (549755813888) := by simp only [q11EdgeS005G027082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G027082F04LogPositive.hi = N3.frac (1685102433183) (549755813888) := by simp only [q11EdgeS005G027082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G027082F04LogValue.lo = N3.frac (1685102431575) (549755813888) := by simp only [q11EdgeS005G027082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G027082F04LogValue.hi = N3.frac (1685102433183) (549755813888) := by simp only [q11EdgeS005G027082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1685102431575 : Int) * 549755813888 = (1685102431575 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G027082F04LogPositive.lo = q11EdgeS005G027082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1685102433183 : Int) * 549755813888 = (1685102433183 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G027082F04LogPositive.hi = q11EdgeS005G027082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G027082F04AtanMagnitude : Rat := ((62809755764812062697861 : Rat) / 9035711206075000000000)
def q11EdgeS005G027082F04AtanReduced : Rat := ((9035711206075000000000 : Rat) / 62809755764812062697861)
def q11EdgeS005G027082F04AtanRatio : Rat := ((-26666910940512062697861 : Rat) / 260274734265323250791444)
def q11EdgeS005G027082F04AtanDown : Rat := ((-112652419909 : Rat) / 1099511627776)
def q11EdgeS005G027082F04AtanUp : Rat := ((-28163104977 : Rat) / 274877906944)
def q11EdgeS005G027082F04AtanIndex : Nat := 1
theorem q11EdgeS005G027082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G027082F04AtanArgument = q11EdgeS005G027082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS005G027082F04AtanArgument = N3.frac (62809755764812062697861) (9035711206075000000000) := by simp only [q11EdgeS005G027082F04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (9035711206075000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 9035711206075000000000 ≤ (62809755764812062697861 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G027082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G027082F04AtanMagnitude = N3.frac (62809755764812062697861) (9035711206075000000000) := by simp only [q11EdgeS005G027082F04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (9035711206075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (9035711206075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (62809755764812062697861 : Int) * 9035711206075000000000 = (62809755764812062697861 : Int) * 9035711206075000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G027082F04AtanArgument = q11EdgeS005G027082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G027082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS005G027082F04AtanMagnitude = q11EdgeS005G027082F04AtanReduced := by
  have hBridge1 : q11EdgeS005G027082F04AtanMagnitude = N3.frac (62809755764812062697861) (9035711206075000000000) := by simp only [q11EdgeS005G027082F04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (9035711206075000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 9035711206075000000000 < (62809755764812062697861 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G027082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (9035711206075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (62809755764812062697861 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (62809755764812062697861 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 9035711206075000000000 * (62809755764812062697861 : Int) = (9035711206075000000000 : Int) * 1 * (62809755764812062697861 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G027082F04AtanMagnitude) = N3.frac (9035711206075000000000) (62809755764812062697861) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G027082F04AtanReduced = N3.frac (9035711206075000000000) (62809755764812062697861) := by simp only [q11EdgeS005G027082F04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (62809755764812062697861 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (62809755764812062697861 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9035711206075000000000 : Int) * 62809755764812062697861 = (9035711206075000000000 : Int) * 62809755764812062697861 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G027082F04AtanMagnitude) = q11EdgeS005G027082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G027082F04AtanIndex_exact : atIdx q11EdgeS005G027082F04AtanReduced = q11EdgeS005G027082F04AtanIndex := by
  have hBridge1 : q11EdgeS005G027082F04AtanReduced = N3.frac (9035711206075000000000) (62809755764812062697861) := by simp only [q11EdgeS005G027082F04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (62809755764812062697861 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 62809755764812062697861 ≤ (9035711206075000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G027082F04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (62809755764812062697861 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (9035711206075000000000 : Int) * 8 < (3 : Int) * 62809755764812062697861 := by decide +kernel
  have hBridge25 : q11EdgeS005G027082F04AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G027082F04AtanIndex]
theorem q11EdgeS005G027082F04AtanRatio_exact : (q11EdgeS005G027082F04AtanReduced - (q11EdgeS005G027082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS005G027082F04AtanReduced * ((q11EdgeS005G027082F04AtanIndex : Rat) / 4)) = q11EdgeS005G027082F04AtanRatio := by
  have hBridge1 : q11EdgeS005G027082F04AtanReduced = N3.frac (9035711206075000000000) (62809755764812062697861) := by simp only [q11EdgeS005G027082F04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G027082F04AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G027082F04AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G027082F04AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G027082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (62809755764812062697861 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (251239023059248250791444 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((9035711206075000000000 : Int) * 4 - (1 : Int) * 62809755764812062697861) * (251239023059248250791444 : Int) = (-26666910940512062697861 : Int) * 62809755764812062697861 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G027082F04AtanReduced - ((q11EdgeS005G027082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (-26666910940512062697861) (251239023059248250791444) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (62809755764812062697861 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (62809755764812062697861 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9035711206075000000000 : Int) * (1 : Int) * (62809755764812062697861 : Int) = (2258927801518750000000 : Int) * 62809755764812062697861 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G027082F04AtanReduced * ((q11EdgeS005G027082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (2258927801518750000000) (62809755764812062697861) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (62809755764812062697861 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (62809755764812062697861 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 62809755764812062697861 + (2258927801518750000000 : Int) * 1) * (62809755764812062697861 : Int) = (65068683566330812697861 : Int) * 1 * 62809755764812062697861 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G027082F04AtanReduced * ((q11EdgeS005G027082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (65068683566330812697861) (62809755764812062697861) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (251239023059248250791444 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (62809755764812062697861 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (260274734265323250791444 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (65068683566330812697861 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-26666910940512062697861 : Int) * 62809755764812062697861 * (260274734265323250791444 : Int) = (-26666910940512062697861 : Int) * 251239023059248250791444 * (65068683566330812697861 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G027082F04AtanReduced - ((q11EdgeS005G027082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G027082F04AtanReduced * ((q11EdgeS005G027082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-26666910940512062697861) (260274734265323250791444) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G027082F04AtanRatio = N3.frac (-26666910940512062697861) (260274734265323250791444) := by simp only [q11EdgeS005G027082F04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (260274734265323250791444 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (260274734265323250791444 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-26666910940512062697861 : Int) * 260274734265323250791444 = (-26666910940512062697861 : Int) * 260274734265323250791444 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G027082F04AtanReduced - ((q11EdgeS005G027082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G027082F04AtanReduced * ((q11EdgeS005G027082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G027082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G027082F04AtanDown_exact : rdn q11EdgeS005G027082F04AtanRatio = q11EdgeS005G027082F04AtanDown := by
  have hBridge1 : q11EdgeS005G027082F04AtanRatio = N3.frac (-26666910940512062697861) (260274734265323250791444) := by simp only [q11EdgeS005G027082F04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (260274734265323250791444 : Nat) := by decide +kernel
  have hInt3 : (-112652419909 : Int) * 260274734265323250791444 ≤ (-26666910940512062697861 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-26666910940512062697861 : Int) * 1099511627776 < ((-112652419909 : Int)+1) * 260274734265323250791444 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G027082F04AtanRatio) = N3.frac (-112652419909) 1099511627776 := root129_rdn_cert (-112652419909 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G027082F04AtanDown = N3.frac (-112652419909) (1099511627776) := by simp only [q11EdgeS005G027082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-112652419909 : Int) * 1099511627776 = (-112652419909 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G027082F04AtanRatio) = q11EdgeS005G027082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G027082F04AtanUp_exact : rup q11EdgeS005G027082F04AtanRatio = q11EdgeS005G027082F04AtanUp := by
  have hBridge1 : q11EdgeS005G027082F04AtanRatio = N3.frac (-26666910940512062697861) (260274734265323250791444) := by simp only [q11EdgeS005G027082F04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (260274734265323250791444 : Nat) := by decide +kernel
  have hInt3 : ((-112652419908 : Int)-1) * 260274734265323250791444 < (-26666910940512062697861 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-26666910940512062697861 : Int) * 1099511627776 ≤ (-112652419908 : Int) * 260274734265323250791444 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G027082F04AtanRatio) = N3.frac (-112652419908) 1099511627776 := root129_rup_cert (-112652419908 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G027082F04AtanUp = N3.frac (-28163104977) (274877906944) := by simp only [q11EdgeS005G027082F04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-112652419908 : Int) * 274877906944 = (-28163104977 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G027082F04AtanRatio) = q11EdgeS005G027082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G027082F04AtanH0 : Rat := ((8916383099454842973545957296012088728323582286784687198464638116029638988729289692774290261310496045072223285155315028091933 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G027082F04AtanH1 : Rat := ((2451641945731094565348226701049653067906486521328772908982422674396525226421409704391132914112950747 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G027082F04AtanH2 : Rat := ((1215318424545993175598327537757632765588118129735150220939160021328263472493 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G027082F04AtanH3 : Rat := ((143517477744985701164859131569190602050498104271055 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G027082F04AtanH4 : Rat := ((13183968906358737985653407 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G027082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G027082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G027082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G027082F04AtanP1 : Rat := ((12690567711353659568281 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G027082F04AtanP2 : Rat := ((161050508836452060916951191839818703301294961 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G027082F04AtanP3 : Rat := ((2043822387336955757498600859225011591710121629268449476375500732041 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G027082F04AtanP4 : Rat := ((25937266396480123356295920726231541097692238076038319729830867077165597825689819523991521 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G027082F04AtanP5 : Rat := ((329158635451948939954874409133514906231463059959751808925462227427075310174369311592762920104250077238764545401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G027082F04AtanP6 : Rat := ((4177209950979733210321906297034484232113931646040380688367677591116668312324393057095156712722420486883575355227046520795326884025681 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G027082F04AtanH6_exact : hsum (-q11EdgeS005G027082F04AtanDown ^ 2) 6 0 = q11EdgeS005G027082F04AtanH6 := by
  have hBridge1 : q11EdgeS005G027082F04AtanDown = N3.frac (-112652419909) (1099511627776) := by simp only [q11EdgeS005G027082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-112652419909 : Int) * (-112652419909 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12690567711353659568281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G027082F04AtanDown * q11EdgeS005G027082F04AtanDown) = N3.frac (12690567711353659568281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082F04AtanDown ^ 2) = (q11EdgeS005G027082F04AtanDown * q11EdgeS005G027082F04AtanDown) := pow_two q11EdgeS005G027082F04AtanDown
  have hBridge8 : (q11EdgeS005G027082F04AtanDown ^ 2) = N3.frac (12690567711353659568281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G027082F04AtanDown ^ 2)) = N3.frac (-12690567711353659568281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12690567711353659568281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G027082F04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G027082F04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G027082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G027082F04AtanH5_exact : hsum (-q11EdgeS005G027082F04AtanDown ^ 2) 5 1 = q11EdgeS005G027082F04AtanH5 := by
  have hBridge1 : q11EdgeS005G027082F04AtanDown = N3.frac (-112652419909) (1099511627776) := by simp only [q11EdgeS005G027082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-112652419909 : Int) * (-112652419909 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12690567711353659568281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G027082F04AtanDown * q11EdgeS005G027082F04AtanDown) = N3.frac (12690567711353659568281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082F04AtanDown ^ 2) = (q11EdgeS005G027082F04AtanDown * q11EdgeS005G027082F04AtanDown) := pow_two q11EdgeS005G027082F04AtanDown
  have hBridge8 : (q11EdgeS005G027082F04AtanDown ^ 2) = N3.frac (12690567711353659568281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G027082F04AtanDown ^ 2)) = N3.frac (-12690567711353659568281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12690567711353659568281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G027082F04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G027082F04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G027082F04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G027082F04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-12690567711353659568281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G027082F04AtanDown ^ 2)) * q11EdgeS005G027082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G027082F04AtanDown ^ 2)) * q11EdgeS005G027082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G027082F04AtanDown ^ 2)) * q11EdgeS005G027082F04AtanH6)) = q11EdgeS005G027082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G027082F04AtanDown ^ 2) 5 0 q11EdgeS005G027082F04AtanH6 q11EdgeS005G027082F04AtanH5 q11EdgeS005G027082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_a335ebce067c467f : q11EdgeS005G027082F04AtanH4 = N3.frac (13183968906358737985653407) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G027082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082F04AtanH4_exact : hsum (-q11EdgeS005G027082F04AtanDown ^ 2) 4 2 = q11EdgeS005G027082F04AtanH4 := by
  have hBridge1 : q11EdgeS005G027082F04AtanDown = N3.frac (-112652419909) (1099511627776) := by simp only [q11EdgeS005G027082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-112652419909 : Int) * (-112652419909 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12690567711353659568281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G027082F04AtanDown * q11EdgeS005G027082F04AtanDown) = N3.frac (12690567711353659568281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082F04AtanDown ^ 2) = (q11EdgeS005G027082F04AtanDown * q11EdgeS005G027082F04AtanDown) := pow_two q11EdgeS005G027082F04AtanDown
  have hBridge8 : (q11EdgeS005G027082F04AtanDown ^ 2) = N3.frac (12690567711353659568281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G027082F04AtanDown ^ 2)) = N3.frac (-12690567711353659568281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12690567711353659568281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G027082F04AtanH4 = N3.frac (13183968906358737985653407) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a335ebce067c467f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G027082F04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G027082F04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-12690567711353659568281 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-12690567711353659568281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G027082F04AtanDown ^ 2)) * q11EdgeS005G027082F04AtanH5) = N3.frac (-12690567711353659568281) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-12690567711353659568281 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13183968906358737985653407 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G027082F04AtanDown ^ 2)) * q11EdgeS005G027082F04AtanH5)) = N3.frac (13183968906358737985653407) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13183968906358737985653407 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13183968906358737985653407 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G027082F04AtanDown ^ 2)) * q11EdgeS005G027082F04AtanH5)) = q11EdgeS005G027082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G027082F04AtanDown ^ 2) 4 1 q11EdgeS005G027082F04AtanH5 q11EdgeS005G027082F04AtanH4 q11EdgeS005G027082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f71cdaa3cb648243 : q11EdgeS005G027082F04AtanH3 = N3.frac (143517477744985701164859131569190602050498104271055) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G027082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082F04AtanH3_exact : hsum (-q11EdgeS005G027082F04AtanDown ^ 2) 3 3 = q11EdgeS005G027082F04AtanH3 := by
  have hBridge1 : q11EdgeS005G027082F04AtanDown = N3.frac (-112652419909) (1099511627776) := by simp only [q11EdgeS005G027082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-112652419909 : Int) * (-112652419909 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12690567711353659568281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G027082F04AtanDown * q11EdgeS005G027082F04AtanDown) = N3.frac (12690567711353659568281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082F04AtanDown ^ 2) = (q11EdgeS005G027082F04AtanDown * q11EdgeS005G027082F04AtanDown) := pow_two q11EdgeS005G027082F04AtanDown
  have hBridge8 : (q11EdgeS005G027082F04AtanDown ^ 2) = N3.frac (12690567711353659568281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G027082F04AtanDown ^ 2)) = N3.frac (-12690567711353659568281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12690567711353659568281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G027082F04AtanH3 = N3.frac (143517477744985701164859131569190602050498104271055) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f71cdaa3cb648243
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G027082F04AtanH4 = N3.frac (13183968906358737985653407) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a335ebce067c467f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-12690567711353659568281 : Int) * (13183968906358737985653407 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-167312050110526819615095267103059556491316783367 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G027082F04AtanDown ^ 2)) * q11EdgeS005G027082F04AtanH4) = N3.frac (-167312050110526819615095267103059556491316783367) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-167312050110526819615095267103059556491316783367 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143517477744985701164859131569190602050498104271055 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G027082F04AtanDown ^ 2)) * q11EdgeS005G027082F04AtanH4)) = N3.frac (143517477744985701164859131569190602050498104271055) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143517477744985701164859131569190602050498104271055 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143517477744985701164859131569190602050498104271055 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G027082F04AtanDown ^ 2)) * q11EdgeS005G027082F04AtanH4)) = q11EdgeS005G027082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G027082F04AtanDown ^ 2) 3 2 q11EdgeS005G027082F04AtanH4 q11EdgeS005G027082F04AtanH3 q11EdgeS005G027082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d58f73a1a1149c1a : q11EdgeS005G027082F04AtanH2 = N3.frac (1215318424545993175598327537757632765588118129735150220939160021328263472493) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G027082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082F04AtanH2_exact : hsum (-q11EdgeS005G027082F04AtanDown ^ 2) 2 4 = q11EdgeS005G027082F04AtanH2 := by
  have hBridge1 : q11EdgeS005G027082F04AtanDown = N3.frac (-112652419909) (1099511627776) := by simp only [q11EdgeS005G027082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-112652419909 : Int) * (-112652419909 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12690567711353659568281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G027082F04AtanDown * q11EdgeS005G027082F04AtanDown) = N3.frac (12690567711353659568281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082F04AtanDown ^ 2) = (q11EdgeS005G027082F04AtanDown * q11EdgeS005G027082F04AtanDown) := pow_two q11EdgeS005G027082F04AtanDown
  have hBridge8 : (q11EdgeS005G027082F04AtanDown ^ 2) = N3.frac (12690567711353659568281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G027082F04AtanDown ^ 2)) = N3.frac (-12690567711353659568281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12690567711353659568281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G027082F04AtanH2 = N3.frac (1215318424545993175598327537757632765588118129735150220939160021328263472493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d58f73a1a1149c1a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G027082F04AtanH3 = N3.frac (143517477744985701164859131569190602050498104271055) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f71cdaa3cb648243
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-12690567711353659568281 : Int) * (143517477744985701164859131569190602050498104271055 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1821318269085432960579526051441953176065642159930743407822615233504406455 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G027082F04AtanDown ^ 2)) * q11EdgeS005G027082F04AtanH3) = N3.frac (-1821318269085432960579526051441953176065642159930743407822615233504406455) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1821318269085432960579526051441953176065642159930743407822615233504406455 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1215318424545993175598327537757632765588118129735150220939160021328263472493 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G027082F04AtanDown ^ 2)) * q11EdgeS005G027082F04AtanH3)) = N3.frac (1215318424545993175598327537757632765588118129735150220939160021328263472493) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1215318424545993175598327537757632765588118129735150220939160021328263472493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1215318424545993175598327537757632765588118129735150220939160021328263472493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G027082F04AtanDown ^ 2)) * q11EdgeS005G027082F04AtanH3)) = q11EdgeS005G027082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G027082F04AtanDown ^ 2) 2 3 q11EdgeS005G027082F04AtanH3 q11EdgeS005G027082F04AtanH2 q11EdgeS005G027082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_fa4ce643947a0ef8 : q11EdgeS005G027082F04AtanH1 = N3.frac (2451641945731094565348226701049653067906486521328772908982422674396525226421409704391132914112950747) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G027082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082F04AtanH1_exact : hsum (-q11EdgeS005G027082F04AtanDown ^ 2) 1 5 = q11EdgeS005G027082F04AtanH1 := by
  have hBridge1 : q11EdgeS005G027082F04AtanDown = N3.frac (-112652419909) (1099511627776) := by simp only [q11EdgeS005G027082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-112652419909 : Int) * (-112652419909 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12690567711353659568281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G027082F04AtanDown * q11EdgeS005G027082F04AtanDown) = N3.frac (12690567711353659568281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082F04AtanDown ^ 2) = (q11EdgeS005G027082F04AtanDown * q11EdgeS005G027082F04AtanDown) := pow_two q11EdgeS005G027082F04AtanDown
  have hBridge8 : (q11EdgeS005G027082F04AtanDown ^ 2) = N3.frac (12690567711353659568281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G027082F04AtanDown ^ 2)) = N3.frac (-12690567711353659568281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12690567711353659568281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G027082F04AtanH1 = N3.frac (2451641945731094565348226701049653067906486521328772908982422674396525226421409704391132914112950747) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fa4ce643947a0ef8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G027082F04AtanH2 = N3.frac (1215318424545993175598327537757632765588118129735150220939160021328263472493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d58f73a1a1149c1a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-12690567711353659568281 : Int) * (1215318424545993175598327537757632765588118129735150220939160021328263472493 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-15423080757556579818023369576179624459637201993161040306410382638138556855230130885388296298794533 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G027082F04AtanDown ^ 2)) * q11EdgeS005G027082F04AtanH2) = N3.frac (-15423080757556579818023369576179624459637201993161040306410382638138556855230130885388296298794533) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-15423080757556579818023369576179624459637201993161040306410382638138556855230130885388296298794533 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2451641945731094565348226701049653067906486521328772908982422674396525226421409704391132914112950747 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G027082F04AtanDown ^ 2)) * q11EdgeS005G027082F04AtanH2)) = N3.frac (2451641945731094565348226701049653067906486521328772908982422674396525226421409704391132914112950747) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2451641945731094565348226701049653067906486521328772908982422674396525226421409704391132914112950747 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2451641945731094565348226701049653067906486521328772908982422674396525226421409704391132914112950747 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G027082F04AtanDown ^ 2)) * q11EdgeS005G027082F04AtanH2)) = q11EdgeS005G027082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G027082F04AtanDown ^ 2) 1 4 q11EdgeS005G027082F04AtanH2 q11EdgeS005G027082F04AtanH1 q11EdgeS005G027082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b00e04ad2618e861 : q11EdgeS005G027082F04AtanH0 = N3.frac (8916383099454842973545957296012088728323582286784687198464638116029638988729289692774290261310496045072223285155315028091933) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G027082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082F04AtanH0_exact : hsum (-q11EdgeS005G027082F04AtanDown ^ 2) 0 6 = q11EdgeS005G027082F04AtanH0 := by
  have hBridge1 : q11EdgeS005G027082F04AtanDown = N3.frac (-112652419909) (1099511627776) := by simp only [q11EdgeS005G027082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-112652419909 : Int) * (-112652419909 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12690567711353659568281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G027082F04AtanDown * q11EdgeS005G027082F04AtanDown) = N3.frac (12690567711353659568281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082F04AtanDown ^ 2) = (q11EdgeS005G027082F04AtanDown * q11EdgeS005G027082F04AtanDown) := pow_two q11EdgeS005G027082F04AtanDown
  have hBridge8 : (q11EdgeS005G027082F04AtanDown ^ 2) = N3.frac (12690567711353659568281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G027082F04AtanDown ^ 2)) = N3.frac (-12690567711353659568281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12690567711353659568281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G027082F04AtanH0 = N3.frac (8916383099454842973545957296012088728323582286784687198464638116029638988729289692774290261310496045072223285155315028091933) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b00e04ad2618e861
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G027082F04AtanH1 = N3.frac (2451641945731094565348226701049653067906486521328772908982422674396525226421409704391132914112950747) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fa4ce643947a0ef8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-12690567711353659568281 : Int) * (2451641945731094565348226701049653067906486521328772908982422674396525226421409704391132914112950747 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-31112728116295289611802634978347416228848285368572273493596554383705021559065046617430887805181540853181205730255036455907 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G027082F04AtanDown ^ 2)) * q11EdgeS005G027082F04AtanH1) = N3.frac (-31112728116295289611802634978347416228848285368572273493596554383705021559065046617430887805181540853181205730255036455907) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-31112728116295289611802634978347416228848285368572273493596554383705021559065046617430887805181540853181205730255036455907 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8916383099454842973545957296012088728323582286784687198464638116029638988729289692774290261310496045072223285155315028091933 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G027082F04AtanDown ^ 2)) * q11EdgeS005G027082F04AtanH1)) = N3.frac (8916383099454842973545957296012088728323582286784687198464638116029638988729289692774290261310496045072223285155315028091933) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8916383099454842973545957296012088728323582286784687198464638116029638988729289692774290261310496045072223285155315028091933 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8916383099454842973545957296012088728323582286784687198464638116029638988729289692774290261310496045072223285155315028091933 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G027082F04AtanDown ^ 2)) * q11EdgeS005G027082F04AtanH1)) = q11EdgeS005G027082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G027082F04AtanDown ^ 2) 0 5 q11EdgeS005G027082F04AtanH1 q11EdgeS005G027082F04AtanH0 q11EdgeS005G027082F04AtanH1_exact hBridge33
theorem q11EdgeS005G027082F04AtanP0_exact : (q11EdgeS005G027082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G027082F04AtanP0 := by
  have hBridge1 : q11EdgeS005G027082F04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G027082F04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G027082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a62ba2e164678e9c : q11EdgeS005G027082F04AtanP1 = N3.frac (12690567711353659568281) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G027082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082F04AtanP1_exact : (q11EdgeS005G027082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G027082F04AtanP1 := by
  have hBridge1 : q11EdgeS005G027082F04AtanP1 = N3.frac (12690567711353659568281) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a62ba2e164678e9c
  have hBridge2 : q11EdgeS005G027082F04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G027082F04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G027082F04AtanDown = N3.frac (-112652419909) (1099511627776) := by simp only [q11EdgeS005G027082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-112652419909 : Int) * (-112652419909 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12690567711353659568281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G027082F04AtanDown * q11EdgeS005G027082F04AtanDown) = N3.frac (12690567711353659568281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082F04AtanDown ^ 2) = (q11EdgeS005G027082F04AtanDown * q11EdgeS005G027082F04AtanDown) := pow_two q11EdgeS005G027082F04AtanDown
  have hBridge10 : (q11EdgeS005G027082F04AtanDown ^ 2) = N3.frac (12690567711353659568281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (12690567711353659568281 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12690567711353659568281 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G027082F04AtanP0 * (q11EdgeS005G027082F04AtanDown ^ 2)) = N3.frac (12690567711353659568281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12690567711353659568281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (12690567711353659568281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G027082F04AtanP0 * (q11EdgeS005G027082F04AtanDown ^ 2)) = q11EdgeS005G027082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082F04AtanDown ^ 2) 0 q11EdgeS005G027082F04AtanP0 q11EdgeS005G027082F04AtanP1 q11EdgeS005G027082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f4f511569fb774fb : q11EdgeS005G027082F04AtanP2 = N3.frac (161050508836452060916951191839818703301294961) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G027082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082F04AtanP2_exact : (q11EdgeS005G027082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G027082F04AtanP2 := by
  have hBridge1 : q11EdgeS005G027082F04AtanP2 = N3.frac (161050508836452060916951191839818703301294961) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f4f511569fb774fb
  have hBridge2 : q11EdgeS005G027082F04AtanP1 = N3.frac (12690567711353659568281) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a62ba2e164678e9c
  have hBridge3 : q11EdgeS005G027082F04AtanDown = N3.frac (-112652419909) (1099511627776) := by simp only [q11EdgeS005G027082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-112652419909 : Int) * (-112652419909 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12690567711353659568281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G027082F04AtanDown * q11EdgeS005G027082F04AtanDown) = N3.frac (12690567711353659568281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082F04AtanDown ^ 2) = (q11EdgeS005G027082F04AtanDown * q11EdgeS005G027082F04AtanDown) := pow_two q11EdgeS005G027082F04AtanDown
  have hBridge10 : (q11EdgeS005G027082F04AtanDown ^ 2) = N3.frac (12690567711353659568281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12690567711353659568281 : Int) * (12690567711353659568281 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (161050508836452060916951191839818703301294961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G027082F04AtanP1 * (q11EdgeS005G027082F04AtanDown ^ 2)) = N3.frac (161050508836452060916951191839818703301294961) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (161050508836452060916951191839818703301294961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (161050508836452060916951191839818703301294961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G027082F04AtanP1 * (q11EdgeS005G027082F04AtanDown ^ 2)) = q11EdgeS005G027082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082F04AtanDown ^ 2) 1 q11EdgeS005G027082F04AtanP1 q11EdgeS005G027082F04AtanP2 q11EdgeS005G027082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_5679135ffe1c07b3 : q11EdgeS005G027082F04AtanP3 = N3.frac (2043822387336955757498600859225011591710121629268449476375500732041) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G027082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082F04AtanP3_exact : (q11EdgeS005G027082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G027082F04AtanP3 := by
  have hBridge1 : q11EdgeS005G027082F04AtanP3 = N3.frac (2043822387336955757498600859225011591710121629268449476375500732041) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5679135ffe1c07b3
  have hBridge2 : q11EdgeS005G027082F04AtanP2 = N3.frac (161050508836452060916951191839818703301294961) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f4f511569fb774fb
  have hBridge3 : q11EdgeS005G027082F04AtanDown = N3.frac (-112652419909) (1099511627776) := by simp only [q11EdgeS005G027082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-112652419909 : Int) * (-112652419909 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12690567711353659568281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G027082F04AtanDown * q11EdgeS005G027082F04AtanDown) = N3.frac (12690567711353659568281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082F04AtanDown ^ 2) = (q11EdgeS005G027082F04AtanDown * q11EdgeS005G027082F04AtanDown) := pow_two q11EdgeS005G027082F04AtanDown
  have hBridge10 : (q11EdgeS005G027082F04AtanDown ^ 2) = N3.frac (12690567711353659568281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (161050508836452060916951191839818703301294961 : Int) * (12690567711353659568281 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2043822387336955757498600859225011591710121629268449476375500732041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G027082F04AtanP2 * (q11EdgeS005G027082F04AtanDown ^ 2)) = N3.frac (2043822387336955757498600859225011591710121629268449476375500732041) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2043822387336955757498600859225011591710121629268449476375500732041 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2043822387336955757498600859225011591710121629268449476375500732041 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G027082F04AtanP2 * (q11EdgeS005G027082F04AtanDown ^ 2)) = q11EdgeS005G027082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082F04AtanDown ^ 2) 2 q11EdgeS005G027082F04AtanP2 q11EdgeS005G027082F04AtanP3 q11EdgeS005G027082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_4e98033e702d029f : q11EdgeS005G027082F04AtanP4 = N3.frac (25937266396480123356295920726231541097692238076038319729830867077165597825689819523991521) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G027082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082F04AtanP4_exact : (q11EdgeS005G027082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G027082F04AtanP4 := by
  have hBridge1 : q11EdgeS005G027082F04AtanP4 = N3.frac (25937266396480123356295920726231541097692238076038319729830867077165597825689819523991521) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4e98033e702d029f
  have hBridge2 : q11EdgeS005G027082F04AtanP3 = N3.frac (2043822387336955757498600859225011591710121629268449476375500732041) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5679135ffe1c07b3
  have hBridge3 : q11EdgeS005G027082F04AtanDown = N3.frac (-112652419909) (1099511627776) := by simp only [q11EdgeS005G027082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-112652419909 : Int) * (-112652419909 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12690567711353659568281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G027082F04AtanDown * q11EdgeS005G027082F04AtanDown) = N3.frac (12690567711353659568281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082F04AtanDown ^ 2) = (q11EdgeS005G027082F04AtanDown * q11EdgeS005G027082F04AtanDown) := pow_two q11EdgeS005G027082F04AtanDown
  have hBridge10 : (q11EdgeS005G027082F04AtanDown ^ 2) = N3.frac (12690567711353659568281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2043822387336955757498600859225011591710121629268449476375500732041 : Int) * (12690567711353659568281 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (25937266396480123356295920726231541097692238076038319729830867077165597825689819523991521 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G027082F04AtanP3 * (q11EdgeS005G027082F04AtanDown ^ 2)) = N3.frac (25937266396480123356295920726231541097692238076038319729830867077165597825689819523991521) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (25937266396480123356295920726231541097692238076038319729830867077165597825689819523991521 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (25937266396480123356295920726231541097692238076038319729830867077165597825689819523991521 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G027082F04AtanP3 * (q11EdgeS005G027082F04AtanDown ^ 2)) = q11EdgeS005G027082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082F04AtanDown ^ 2) 3 q11EdgeS005G027082F04AtanP3 q11EdgeS005G027082F04AtanP4 q11EdgeS005G027082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_26cfb5617d310bf9 : q11EdgeS005G027082F04AtanP5 = N3.frac (329158635451948939954874409133514906231463059959751808925462227427075310174369311592762920104250077238764545401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G027082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082F04AtanP5_exact : (q11EdgeS005G027082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G027082F04AtanP5 := by
  have hBridge1 : q11EdgeS005G027082F04AtanP5 = N3.frac (329158635451948939954874409133514906231463059959751808925462227427075310174369311592762920104250077238764545401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_26cfb5617d310bf9
  have hBridge2 : q11EdgeS005G027082F04AtanP4 = N3.frac (25937266396480123356295920726231541097692238076038319729830867077165597825689819523991521) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4e98033e702d029f
  have hBridge3 : q11EdgeS005G027082F04AtanDown = N3.frac (-112652419909) (1099511627776) := by simp only [q11EdgeS005G027082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-112652419909 : Int) * (-112652419909 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12690567711353659568281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G027082F04AtanDown * q11EdgeS005G027082F04AtanDown) = N3.frac (12690567711353659568281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082F04AtanDown ^ 2) = (q11EdgeS005G027082F04AtanDown * q11EdgeS005G027082F04AtanDown) := pow_two q11EdgeS005G027082F04AtanDown
  have hBridge10 : (q11EdgeS005G027082F04AtanDown ^ 2) = N3.frac (12690567711353659568281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (25937266396480123356295920726231541097692238076038319729830867077165597825689819523991521 : Int) * (12690567711353659568281 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (329158635451948939954874409133514906231463059959751808925462227427075310174369311592762920104250077238764545401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G027082F04AtanP4 * (q11EdgeS005G027082F04AtanDown ^ 2)) = N3.frac (329158635451948939954874409133514906231463059959751808925462227427075310174369311592762920104250077238764545401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (329158635451948939954874409133514906231463059959751808925462227427075310174369311592762920104250077238764545401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (329158635451948939954874409133514906231463059959751808925462227427075310174369311592762920104250077238764545401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G027082F04AtanP4 * (q11EdgeS005G027082F04AtanDown ^ 2)) = q11EdgeS005G027082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082F04AtanDown ^ 2) 4 q11EdgeS005G027082F04AtanP4 q11EdgeS005G027082F04AtanP5 q11EdgeS005G027082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_43e7164761e48106 : q11EdgeS005G027082F04AtanP6 = N3.frac (4177209950979733210321906297034484232113931646040380688367677591116668312324393057095156712722420486883575355227046520795326884025681) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G027082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082F04AtanP6_exact : (q11EdgeS005G027082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G027082F04AtanP6 := by
  have hBridge1 : q11EdgeS005G027082F04AtanP6 = N3.frac (4177209950979733210321906297034484232113931646040380688367677591116668312324393057095156712722420486883575355227046520795326884025681) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_43e7164761e48106
  have hBridge2 : q11EdgeS005G027082F04AtanP5 = N3.frac (329158635451948939954874409133514906231463059959751808925462227427075310174369311592762920104250077238764545401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_26cfb5617d310bf9
  have hBridge3 : q11EdgeS005G027082F04AtanDown = N3.frac (-112652419909) (1099511627776) := by simp only [q11EdgeS005G027082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-112652419909 : Int) * (-112652419909 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12690567711353659568281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G027082F04AtanDown * q11EdgeS005G027082F04AtanDown) = N3.frac (12690567711353659568281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082F04AtanDown ^ 2) = (q11EdgeS005G027082F04AtanDown * q11EdgeS005G027082F04AtanDown) := pow_two q11EdgeS005G027082F04AtanDown
  have hBridge10 : (q11EdgeS005G027082F04AtanDown ^ 2) = N3.frac (12690567711353659568281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (329158635451948939954874409133514906231463059959751808925462227427075310174369311592762920104250077238764545401 : Int) * (12690567711353659568281 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (4177209950979733210321906297034484232113931646040380688367677591116668312324393057095156712722420486883575355227046520795326884025681 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G027082F04AtanP5 * (q11EdgeS005G027082F04AtanDown ^ 2)) = N3.frac (4177209950979733210321906297034484232113931646040380688367677591116668312324393057095156712722420486883575355227046520795326884025681) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4177209950979733210321906297034484232113931646040380688367677591116668312324393057095156712722420486883575355227046520795326884025681 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (4177209950979733210321906297034484232113931646040380688367677591116668312324393057095156712722420486883575355227046520795326884025681 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G027082F04AtanP5 * (q11EdgeS005G027082F04AtanDown ^ 2)) = q11EdgeS005G027082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082F04AtanDown ^ 2) 5 q11EdgeS005G027082F04AtanP5 q11EdgeS005G027082F04AtanP6 q11EdgeS005G027082F04AtanP5_exact hBridge19
def q11EdgeS005G027082F04AtanSeries : QI := ⟨((-15786005535792373292605442604227051172476610242410311515087069402145829860790238904465750140024844123138406528038350821746012224187362970606106730205153796455421 : Rat) / (45045 * 2 ^ 520)), ((-15786005535648493059586999186238370351572019347773622399060631431514618999635615235118995537393139201431913192464392817422702354955964543774678838900294792086531 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G027082F04AtanShifted : QI := ⟨((2106736642599292988501943851153226827144763346656339410768148990680003803909453621297120231557374989942485965817444610137295837945477579282190758027109545803476213617719690899 : Rat) / (4295825958251953125 * 2 ^ 520)), ((2106736642613014476818257425809643160869352753254555512748200001167194627781142204276872523744860907851569716979740259165335978247947565442632161535706561240547765618182535533 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G027082F04AtanPositive : QI := ⟨((21054636335847482453154711202055755296060080060677371045139582325505422526403559448331733423955026443635107109018112835244893237211784529964471610442908382902937154113963476627 : Rat) / (4295825958251953125 * 2 ^ 520)), ((21054636335861203941544749716678512485052041532222386749025432656474618276996385461149430889572036644206549310834818660652364222857517487824218109612060102105052297877058042221 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G027082F04AtanValue : QI := ⟨((1570012636187 : Rat) / 1099511627776), ((1570012636189 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_d2f4ac910a4b60ce : q11EdgeS005G027082F04AtanSeries.lo = N3.frac (-15786005535792373292605442604227051172476610242410311515087069402145829860790238904465750140024844123138406528038350821746012224187362970606106730205153796455421) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G027082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c6092825c0f43497 : q11EdgeS005G027082F04AtanSeries.hi = N3.frac (-15786005535648493059586999186238370351572019347773622399060631431514618999635615235118995537393139201431913192464392817422702354955964543774678838900294792086531) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G027082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082F04AtanSeries_exact : atser q11EdgeS005G027082F04AtanRatio = q11EdgeS005G027082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G027082F04AtanRatio q11EdgeS005G027082F04AtanDown q11EdgeS005G027082F04AtanUp q11EdgeS005G027082F04AtanH0 q11EdgeS005G027082F04AtanP6 q11EdgeS005G027082F04AtanSeries
    q11EdgeS005G027082F04AtanDown_exact q11EdgeS005G027082F04AtanUp_exact q11EdgeS005G027082F04AtanH0_exact q11EdgeS005G027082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G027082F04AtanDown = N3.frac (-112652419909) (1099511627776) := by simp only [q11EdgeS005G027082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G027082F04AtanUp = N3.frac (-28163104977) (274877906944) := by simp only [q11EdgeS005G027082F04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G027082F04AtanH0 = N3.frac (8916383099454842973545957296012088728323582286784687198464638116029638988729289692774290261310496045072223285155315028091933) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b00e04ad2618e861
  have hBridge7 : q11EdgeS005G027082F04AtanP6 = N3.frac (4177209950979733210321906297034484232113931646040380688367677591116668312324393057095156712722420486883575355227046520795326884025681) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_43e7164761e48106
  have hInt8 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-112652419909 : Int) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : q11EdgeS005G027082F04AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-112652419909 : Int) * (8916383099454842973545957296012088728323582286784687198464638116029638988729289692774290261310496045072223285155315028091933 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-1004452132989297879639557360019736030563274013397983043752655233134697555248010060797714949676599337098559887751523994827790567371494097 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G027082F04AtanDown * q11EdgeS005G027082F04AtanH0) = N3.frac (-1004452132989297879639557360019736030563274013397983043752655233134697555248010060797714949676599337098559887751523994827790567371494097) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G027082F04AtanDown) = N3.frac (112652419909) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-112652419909) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (112652419909 : Int) * (4177209950979733210321906297034484232113931646040380688367677591116668312324393057095156712722420486883575355227046520795326884025681 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (470572809445822211557976001234879999169338050518664522476210087777604526929041886491447805771766195247272757712281082694512664784177560351683029 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G027082F04AtanDown) * q11EdgeS005G027082F04AtanP6) = N3.frac (470572809445822211557976001234879999169338050518664522476210087777604526929041886491447805771766195247272757712281082694512664784177560351683029) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (470572809445822211557976001234879999169338050518664522476210087777604526929041886491447805771766195247272757712281082694512664784177560351683029 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (470572809445822211557976001234879999169338050518664522476210087777604526929041886491447805771766195247272757712281082694512664784177560351683029 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G027082F04AtanDown) * q11EdgeS005G027082F04AtanP6) / (13 : Rat)) = N3.frac (470572809445822211557976001234879999169338050518664522476210087777604526929041886491447805771766195247272757712281082694512664784177560351683029) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-1004452132989297879639557360019736030563274013397983043752655233134697555248010060797714949676599337098559887751523994827790567371494097 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (470572809445822211557976001234879999169338050518664522476210087777604526929041886491447805771766195247272757712281082694512664784177560351683029 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-15786005535792373292605442604227051172476610242410311515087069402145829860790238904465750140024844123138406528038350821746012224187362970606106730205153796455421 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G027082F04AtanDown * q11EdgeS005G027082F04AtanH0) - (((-q11EdgeS005G027082F04AtanDown) * q11EdgeS005G027082F04AtanP6) / (13 : Rat))) = N3.frac (-15786005535792373292605442604227051172476610242410311515087069402145829860790238904465750140024844123138406528038350821746012224187362970606106730205153796455421) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-1004452132989297879639557360019736030563274013397983043752655233134697555248010060797714949676599337098559887751523994827790567371494097 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (470572809445822211557976001234879999169338050518664522476210087777604526929041886491447805771766195247272757712281082694512664784177560351683029 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-15786005535789112223035983056300954398788052524016068002396975057005069724881940105094131879751458389844408188305287221535066116284289997839152379711916633064451 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G027082F04AtanDown * q11EdgeS005G027082F04AtanH0) + (((-q11EdgeS005G027082F04AtanDown) * q11EdgeS005G027082F04AtanP6) / (13 : Rat))) = N3.frac (-15786005535789112223035983056300954398788052524016068002396975057005069724881940105094131879751458389844408188305287221535066116284289997839152379711916633064451) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-28163104977 : Int) * 1099511627776 - (-112652419909 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge44 : (q11EdgeS005G027082F04AtanUp - q11EdgeS005G027082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-15786005535789112223035983056300954398788052524016068002396975057005069724881940105094131879751458389844408188305287221535066116284289997839152379711916633064451 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-15786005535648493059586999186238370351572019347773622399060631431514618999635615235118995537393139201431913192464392817422702354955964543774678838900294792086531 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G027082F04AtanDown * q11EdgeS005G027082F04AtanH0) + (((-q11EdgeS005G027082F04AtanDown) * q11EdgeS005G027082F04AtanP6) / (13 : Rat))) + (q11EdgeS005G027082F04AtanUp - q11EdgeS005G027082F04AtanDown)) = N3.frac (-15786005535648493059586999186238370351572019347773622399060631431514618999635615235118995537393139201431913192464392817422702354955964543774678838900294792086531) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G027082F04AtanSeries.lo = N3.frac (-15786005535792373292605442604227051172476610242410311515087069402145829860790238904465750140024844123138406528038350821746012224187362970606106730205153796455421) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d2f4ac910a4b60ce
  have hBridge53 : q11EdgeS005G027082F04AtanSeries.hi = N3.frac (-15786005535648493059586999186238370351572019347773622399060631431514618999635615235118995537393139201431913192464392817422702354955964543774678838900294792086531) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c6092825c0f43497
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-15786005535792373292605442604227051172476610242410311515087069402145829860790238904465750140024844123138406528038350821746012224187362970606106730205153796455421 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-15786005535792373292605442604227051172476610242410311515087069402145829860790238904465750140024844123138406528038350821746012224187362970606106730205153796455421 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G027082F04AtanDown * q11EdgeS005G027082F04AtanH0) - (((-q11EdgeS005G027082F04AtanDown) * q11EdgeS005G027082F04AtanP6) / (13 : Rat))) = q11EdgeS005G027082F04AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-15786005535648493059586999186238370351572019347773622399060631431514618999635615235118995537393139201431913192464392817422702354955964543774678838900294792086531 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-15786005535648493059586999186238370351572019347773622399060631431514618999635615235118995537393139201431913192464392817422702354955964543774678838900294792086531 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G027082F04AtanDown * q11EdgeS005G027082F04AtanH0) + (((-q11EdgeS005G027082F04AtanDown) * q11EdgeS005G027082F04AtanP6) / (13 : Rat))) + (q11EdgeS005G027082F04AtanUp - q11EdgeS005G027082F04AtanDown)) = q11EdgeS005G027082F04AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_b1b6bf89fa1a30c9 : q11EdgeS005G027082F04AtanShifted.lo = N3.frac (2106736642599292988501943851153226827144763346656339410768148990680003803909453621297120231557374989942485965817444610137295837945477579282190758027109545803476213617719690899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G027082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0ac3acdaebd880bd : q11EdgeS005G027082F04AtanShifted.hi = N3.frac (2106736642613014476818257425809643160869352753254555512748200001167194627781142204276872523744860907851569716979740259165335978247947565442632161535706561240547765618182535533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G027082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082F04AtanShifted_exact : atanS q11EdgeS005G027082F04AtanReduced = q11EdgeS005G027082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G027082F04AtanReduced q11EdgeS005G027082F04AtanRatio q11EdgeS005G027082F04AtanIndex q11EdgeS005G027082F04AtanSeries q11EdgeS005G027082F04AtanShifted
    q11EdgeS005G027082F04AtanIndex_exact q11EdgeS005G027082F04AtanRatio_exact q11EdgeS005G027082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G027082F04AtanSeries.lo = N3.frac (-15786005535792373292605442604227051172476610242410311515087069402145829860790238904465750140024844123138406528038350821746012224187362970606106730205153796455421) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d2f4ac910a4b60ce
  have hBridge9 : q11EdgeS005G027082F04AtanSeries.hi = N3.frac (-15786005535648493059586999186238370351572019347773622399060631431514618999635615235118995537393139201431913192464392817422702354955964543774678838900294792086531) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c6092825c0f43497
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-15786005535792373292605442604227051172476610242410311515087069402145829860790238904465750140024844123138406528038350821746012224187362970606106730205153796455421 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2106736642599292988501943851153226827144763346656339410768148990680003803909453621297120231557374989942485965817444610137295837945477579282190758027109545803476213617719690899 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G027082F04AtanSeries.lo) = N3.frac (2106736642599292988501943851153226827144763346656339410768148990680003803909453621297120231557374989942485965817444610137295837945477579282190758027109545803476213617719690899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-15786005535648493059586999186238370351572019347773622399060631431514618999635615235118995537393139201431913192464392817422702354955964543774678838900294792086531 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2106736642613014476818257425809643160869352753254555512748200001167194627781142204276872523744860907851569716979740259165335978247947565442632161535706561240547765618182535533 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G027082F04AtanSeries.hi) = N3.frac (2106736642613014476818257425809643160869352753254555512748200001167194627781142204276872523744860907851569716979740259165335978247947565442632161535706561240547765618182535533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G027082F04AtanShifted.lo = N3.frac (2106736642599292988501943851153226827144763346656339410768148990680003803909453621297120231557374989942485965817444610137295837945477579282190758027109545803476213617719690899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b1b6bf89fa1a30c9
  have hBridge21 : q11EdgeS005G027082F04AtanShifted.hi = N3.frac (2106736642613014476818257425809643160869352753254555512748200001167194627781142204276872523744860907851569716979740259165335978247947565442632161535706561240547765618182535533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0ac3acdaebd880bd
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (2106736642599292988501943851153226827144763346656339410768148990680003803909453621297120231557374989942485965817444610137295837945477579282190758027109545803476213617719690899 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2106736642599292988501943851153226827144763346656339410768148990680003803909453621297120231557374989942485965817444610137295837945477579282190758027109545803476213617719690899 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G027082F04AtanSeries.lo) = q11EdgeS005G027082F04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (2106736642613014476818257425809643160869352753254555512748200001167194627781142204276872523744860907851569716979740259165335978247947565442632161535706561240547765618182535533 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2106736642613014476818257425809643160869352753254555512748200001167194627781142204276872523744860907851569716979740259165335978247947565442632161535706561240547765618182535533 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G027082F04AtanSeries.hi) = q11EdgeS005G027082F04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G027082F04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_550fafdcaf424c4a : q11EdgeS005G027082F04AtanPositive.lo = N3.frac (21054636335847482453154711202055755296060080060677371045139582325505422526403559448331733423955026443635107109018112835244893237211784529964471610442908382902937154113963476627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G027082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e2ff34b2a6fe6d90 : q11EdgeS005G027082F04AtanPositive.hi = N3.frac (21054636335861203941544749716678512485052041532222386749025432656474618276996385461149430889572036644206549310834818660652364222857517487824218109612060102105052297877058042221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G027082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082F04AtanPositive_exact : atanP q11EdgeS005G027082F04AtanMagnitude = q11EdgeS005G027082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G027082F04AtanMagnitude q11EdgeS005G027082F04AtanReduced q11EdgeS005G027082F04AtanShifted q11EdgeS005G027082F04AtanPositive
    q11EdgeS005G027082F04AtanReduced_exact q11EdgeS005G027082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G027082F04AtanMagnitude = N3.frac (62809755764812062697861) (9035711206075000000000) := by simp only [q11EdgeS005G027082F04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (9035711206075000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 9035711206075000000000 < (62809755764812062697861 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G027082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G027082F04AtanShifted.lo = N3.frac (2106736642599292988501943851153226827144763346656339410768148990680003803909453621297120231557374989942485965817444610137295837945477579282190758027109545803476213617719690899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b1b6bf89fa1a30c9
  have hBridge24 : q11EdgeS005G027082F04AtanShifted.hi = N3.frac (2106736642613014476818257425809643160869352753254555512748200001167194627781142204276872523744860907851569716979740259165335978247947565442632161535706561240547765618182535533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0ac3acdaebd880bd
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2106736642613014476818257425809643160869352753254555512748200001167194627781142204276872523744860907851569716979740259165335978247947565442632161535706561240547765618182535533 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (21054636335847482453154711202055755296060080060677371045139582325505422526403559448331733423955026443635107109018112835244893237211784529964471610442908382902937154113963476627 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G027082F04AtanShifted.hi) = N3.frac (21054636335847482453154711202055755296060080060677371045139582325505422526403559448331733423955026443635107109018112835244893237211784529964471610442908382902937154113963476627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2106736642599292988501943851153226827144763346656339410768148990680003803909453621297120231557374989942485965817444610137295837945477579282190758027109545803476213617719690899 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (21054636335861203941544749716678512485052041532222386749025432656474618276996385461149430889572036644206549310834818660652364222857517487824218109612060102105052297877058042221 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G027082F04AtanShifted.lo) = N3.frac (21054636335861203941544749716678512485052041532222386749025432656474618276996385461149430889572036644206549310834818660652364222857517487824218109612060102105052297877058042221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G027082F04AtanPositive.lo = N3.frac (21054636335847482453154711202055755296060080060677371045139582325505422526403559448331733423955026443635107109018112835244893237211784529964471610442908382902937154113963476627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_550fafdcaf424c4a
  have hBridge46 : q11EdgeS005G027082F04AtanPositive.hi = N3.frac (21054636335861203941544749716678512485052041532222386749025432656474618276996385461149430889572036644206549310834818660652364222857517487824218109612060102105052297877058042221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e2ff34b2a6fe6d90
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (21054636335847482453154711202055755296060080060677371045139582325505422526403559448331733423955026443635107109018112835244893237211784529964471610442908382902937154113963476627 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (21054636335847482453154711202055755296060080060677371045139582325505422526403559448331733423955026443635107109018112835244893237211784529964471610442908382902937154113963476627 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G027082F04AtanShifted.hi) = q11EdgeS005G027082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (21054636335861203941544749716678512485052041532222386749025432656474618276996385461149430889572036644206549310834818660652364222857517487824218109612060102105052297877058042221 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (21054636335861203941544749716678512485052041532222386749025432656474618276996385461149430889572036644206549310834818660652364222857517487824218109612060102105052297877058042221 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G027082F04AtanShifted.lo) = q11EdgeS005G027082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G027082F04AtanValue_exact : atanI q11EdgeS005G027082F04AtanArgument = q11EdgeS005G027082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G027082F04AtanArgument q11EdgeS005G027082F04AtanMagnitude q11EdgeS005G027082F04AtanPositive q11EdgeS005G027082F04AtanValue
    q11EdgeS005G027082F04AtanMagnitude_exact q11EdgeS005G027082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G027082F04AtanArgument = N3.frac (62809755764812062697861) (9035711206075000000000) := by simp only [q11EdgeS005G027082F04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (9035711206075000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 9035711206075000000000 ≤ (62809755764812062697861 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G027082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G027082F04AtanPositive.lo = N3.frac (21054636335847482453154711202055755296060080060677371045139582325505422526403559448331733423955026443635107109018112835244893237211784529964471610442908382902937154113963476627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_550fafdcaf424c4a
  have hBridge10 : q11EdgeS005G027082F04AtanPositive.hi = N3.frac (21054636335861203941544749716678512485052041532222386749025432656474618276996385461149430889572036644206549310834818660652364222857517487824218109612060102105052297877058042221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e2ff34b2a6fe6d90
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1570012636187 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (21054636335847482453154711202055755296060080060677371045139582325505422526403559448331733423955026443635107109018112835244893237211784529964471610442908382902937154113963476627 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2757407234326097158181363694923348339093387694805648847215816068570652103702795275001773844388800008976508945837404032122390415222475401729120153607842627272957197164899991552 rfl
  have hInt13 : (21054636335847482453154711202055755296060080060677371045139582325505422526403559448331733423955026443635107109018112835244893237211784529964471610442908382902937154113963476627 : Int) * 1099511627776 < ((1570012636187 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 11987580758942073895293049294436572042066476401595336497011669899018382582202061257469916286493235266909660122815190307738628716888465351279598198918501564727042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS005G027082F04AtanPositive.lo) = N3.frac (1570012636187) 1099511627776 := root129_rdn_cert (1570012636187 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1570012636189 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (21054636335861203941544749716678512485052041532222386749025432656474618276996385461149430889572036644206549310834818660652364222857517487824218109612060102105052297877058042221 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3099355276298658900907886147321054115470045837418369400837093548881863758940319503398761538209425432478066361094891591092346248092621056911840146107996096413317128443444330495 rfl
  have hInt17 : (21054636335861203941544749716678512485052041532222386749025432656474618276996385461149430889572036644206549310834818660652364222857517487824218109612060102105052297877058042221 : Int) * 1099511627776 ≤ (1570012636189 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 11645632716969512152566526842038866265689818258982615943390392418707170926964537029072928592672609843408102707557702748768672884018319696096878206418348095586682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS005G027082F04AtanPositive.hi) = N3.frac (1570012636189) 1099511627776 := root129_rup_cert (1570012636189 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G027082F04AtanValue.lo = N3.frac (1570012636187) (1099511627776) := by simp only [q11EdgeS005G027082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G027082F04AtanValue.hi = N3.frac (1570012636189) (1099511627776) := by simp only [q11EdgeS005G027082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1570012636187 : Int) * 1099511627776 = (1570012636187 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G027082F04AtanPositive.lo) = q11EdgeS005G027082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1570012636189 : Int) * 1099511627776 = (1570012636189 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G027082F04AtanPositive.hi) = q11EdgeS005G027082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G027082F04 : EV := ⟨⟨((3718861649115 : Rat) / 1099511627776), ((3718861656487 : Rat) / 1099511627776)⟩, ⟨((1685102431575 : Rat) / 1099511627776), ((1685102433183 : Rat) / 1099511627776)⟩, ⟨((1570012636187 : Rat) / 1099511627776), ((1570012636189 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G027082F04AtU_exact : edge q11EdgeS005G027082F04U q11EdgeS005G027082Y = q11EdgeS005G027082F04 := by
  refine q11Edge082_exact q11EdgeS005G027082F04U q11EdgeS005G027082Y q11EdgeS005G027082F04LogArgument q11EdgeS005G027082F04AtanArgument q11EdgeS005G027082F04LogValue q11EdgeS005G027082F04AtanValue q11EdgeS005G027082F04
    q11EdgeS005G027082F04LogArgument_exact q11EdgeS005G027082F04AtanArgument_exact q11EdgeS005G027082F04LogValue_exact q11EdgeS005G027082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G027082F04U = N3.frac (62809755764812062697861) (13704999256244439445000) := by simp only [q11EdgeS005G027082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 13704999256244439445000 ≤ (62809755764812062697861 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G027082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (2740999851248887889 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 2740999851248887889 ≤ (1807142241215000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G027082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G027082F04LogValue.lo = N3.frac (1685102431575) (549755813888) := by simp only [q11EdgeS005G027082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G027082F04LogValue.hi = N3.frac (1685102433183) (549755813888) := by simp only [q11EdgeS005G027082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (1685102431575 : Int) * (1099511627776 : Int) = (1685102431575 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082F04LogValue.lo) = N3.frac (1685102431575) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (1685102433183 : Int) * (1099511627776 : Int) = (1685102433183 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082F04LogValue.hi) = N3.frac (1685102433183) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G027082F04AtanValue.lo = N3.frac (1570012636187) (1099511627776) := by simp only [q11EdgeS005G027082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G027082F04AtanValue.hi = N3.frac (1570012636189) (1099511627776) := by simp only [q11EdgeS005G027082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((1685102431575 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (585590803799 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082F04LogValue.lo) - (1 : Rat)) = N3.frac (585590803799) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (13704999256244439445000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (15068806040902192946720612024320000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (62809755764812062697861 : Int) * (585590803799 : Int) * (15068806040902192946720612024320000 : Int) = (36780815364735169795411607467973939 : Int) * 13704999256244439445000 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G027082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082F04LogValue.lo) - (1 : Rat))) = N3.frac (36780815364735169795411607467973939) (15068806040902192946720612024320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (47090018877819352958501912576 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (1807142241215000000 : Int) * (1570012636187 : Int) * (47090018877819352958501912576 : Int) = (44331814907731962372612578125 : Int) * 2740999851248887889 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G027082Y * q11EdgeS005G027082F04AtanValue.lo) = N3.frac (44331814907731962372612578125) (47090018877819352958501912576) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (15068806040902192946720612024320000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (47090018877819352958501912576 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (15068806040902192946720612024320000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((36780815364735169795411607467973939 : Int) * 47090018877819352958501912576 + (44331814907731962372612578125 : Int) * 15068806040902192946720612024320000) * (15068806040902192946720612024320000 : Int) = (50966996135209397754647632467973939 : Int) * 15068806040902192946720612024320000 * 47090018877819352958501912576 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G027082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G027082Y * q11EdgeS005G027082F04AtanValue.lo)) = N3.frac (50966996135209397754647632467973939) (15068806040902192946720612024320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((1685102433183 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (585590805407 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082F04LogValue.hi) - (1 : Rat)) = N3.frac (585590805407) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (13704999256244439445000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (15068806040902192946720612024320000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (62809755764812062697861 : Int) * (585590805407 : Int) * (15068806040902192946720612024320000 : Int) = (36780815465733257065229404286134427 : Int) * 13704999256244439445000 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G027082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082F04LogValue.hi) - (1 : Rat))) = N3.frac (36780815465733257065229404286134427) (15068806040902192946720612024320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (47090018877819352958501912576 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (1807142241215000000 : Int) * (1570012636189 : Int) * (47090018877819352958501912576 : Int) = (44331814907788435567650546875 : Int) * 2740999851248887889 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G027082Y * q11EdgeS005G027082F04AtanValue.hi) = N3.frac (44331814907788435567650546875) (47090018877819352958501912576) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (15068806040902192946720612024320000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (47090018877819352958501912576 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (15068806040902192946720612024320000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((36780815465733257065229404286134427 : Int) * 47090018877819352958501912576 + (44331814907788435567650546875 : Int) * 15068806040902192946720612024320000) * (15068806040902192946720612024320000 : Int) = (50966996236225556446877579286134427 : Int) * 15068806040902192946720612024320000 * 47090018877819352958501912576 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G027082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G027082Y * q11EdgeS005G027082F04AtanValue.hi)) = N3.frac (50966996236225556446877579286134427) (15068806040902192946720612024320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (15068806040902192946720612024320000 : Nat) := by decide +kernel
  have hInt79 : (3718861649115 : Int) * 15068806040902192946720612024320000 ≤ (50966996135209397754647632467973939 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (50966996135209397754647632467973939 : Int) * 1099511627776 < ((3718861649115 : Int)+1) * 15068806040902192946720612024320000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G027082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G027082Y * q11EdgeS005G027082F04AtanValue.lo))) = N3.frac (3718861649115) 1099511627776 := root129_rdn_cert (3718861649115 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (15068806040902192946720612024320000 : Nat) := by decide +kernel
  have hInt83 : ((3718861656487 : Int)-1) * 15068806040902192946720612024320000 < (50966996236225556446877579286134427 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (50966996236225556446877579286134427 : Int) * 1099511627776 ≤ (3718861656487 : Int) * 15068806040902192946720612024320000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G027082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G027082Y * q11EdgeS005G027082F04AtanValue.hi))) = N3.frac (3718861656487) 1099511627776 := root129_rup_cert (3718861656487 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G027082F04.g.lo = N3.frac (3718861649115) (1099511627776) := by simp only [q11EdgeS005G027082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (3718861649115 : Int) * 1099511627776 = (3718861649115 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G027082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G027082Y * q11EdgeS005G027082F04AtanValue.lo))) = q11EdgeS005G027082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G027082F04.g.hi = N3.frac (3718861656487) (1099511627776) := by simp only [q11EdgeS005G027082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (3718861656487 : Int) * 1099511627776 = (3718861656487 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G027082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G027082Y * q11EdgeS005G027082F04AtanValue.hi))) = q11EdgeS005G027082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G027082F04.l.lo = N3.frac (1685102431575) (1099511627776) := by simp only [q11EdgeS005G027082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1685102431575 : Int) * 1099511627776 = (1685102431575 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082F04LogValue.lo) = q11EdgeS005G027082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G027082F04.l.hi = N3.frac (1685102433183) (1099511627776) := by simp only [q11EdgeS005G027082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1685102433183 : Int) * 1099511627776 = (1685102433183 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082F04LogValue.hi) = q11EdgeS005G027082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G027082F04.a.lo = N3.frac (1570012636187) (1099511627776) := by simp only [q11EdgeS005G027082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1570012636187 : Int) * 1099511627776 = (1570012636187 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G027082F04AtanValue.lo = q11EdgeS005G027082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G027082F04.a.hi = N3.frac (1570012636189) (1099511627776) := by simp only [q11EdgeS005G027082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (1570012636189 : Int) * 1099511627776 = (1570012636189 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G027082F04AtanValue.hi = q11EdgeS005G027082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G027082F04_exact : edge (q11EdgeS005G027082X + frequencyEdge 4) q11EdgeS005G027082Y = q11EdgeS005G027082F04 := by
  rw [q11EdgeS005G027082F04U_exact]
  exact q11EdgeS005G027082F04AtU_exact

end Li2Lean.P0.Q11Data
end
