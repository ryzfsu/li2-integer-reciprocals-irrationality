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

def q11EdgeS005G009082P05U : Rat := ((13413510514117000493 : Rat) / 84328596357669722500)
def q11EdgeS005G009082P05LogArgument : Rat := ((9452576010767631684594901680919362243049 : Rat) / 7111312163654787188196850393227006250000)
def q11EdgeS005G009082P05AtanArgument : Rat := ((13413510514117000493 : Rat) / 96294619509375000000)
theorem q11EdgeS005G009082P05U_exact : q11EdgeS005G009082X - pinnedEdge 5 = q11EdgeS005G009082P05U := by
  have hBridge1 : q11EdgeS005G009082X = N3.frac (174402064654156015361) (168657192715339445000) := by simp only [q11EdgeS005G009082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (168657192715339445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (84328596357669722500 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((174402064654156015361 : Int) * 32 - (28 : Int) * 168657192715339445000) * (84328596357669722500 : Int) = (13413510514117000493 : Int) * 168657192715339445000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G009082X - pinnedEdge 5) = N3.frac (13413510514117000493) (84328596357669722500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G009082P05U = N3.frac (13413510514117000493) (84328596357669722500) := by simp only [q11EdgeS005G009082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (84328596357669722500 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (84328596357669722500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (13413510514117000493 : Int) * 84328596357669722500 = (13413510514117000493 : Int) * 84328596357669722500 := by decide +kernel
  have hBridge12 : (q11EdgeS005G009082X - pinnedEdge 5) = q11EdgeS005G009082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G009082P05LogArgument_exact : q11EdgeS005G009082P05U ^ 2 + q11EdgeS005G009082Y ^ 2 = q11EdgeS005G009082P05LogArgument := by
  have hBridge1 : q11EdgeS005G009082P05U = N3.frac (13413510514117000493) (84328596357669722500) := by simp only [q11EdgeS005G009082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (84328596357669722500 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (84328596357669722500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (7111312163654787188196850393227006250000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (13413510514117000493 : Int) * (13413510514117000493 : Int) * (7111312163654787188196850393227006250000 : Int) = (179922264312327318882011055919362243049 : Int) * 84328596357669722500 * 84328596357669722500 := by decide +kernel
  have hBridge6 : (q11EdgeS005G009082P05U * q11EdgeS005G009082P05U) = N3.frac (179922264312327318882011055919362243049) (7111312163654787188196850393227006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082P05U ^ 2) = (q11EdgeS005G009082P05U * q11EdgeS005G009082P05U) := pow_two q11EdgeS005G009082P05U
  have hBridge8 : (q11EdgeS005G009082P05U ^ 2) = N3.frac (179922264312327318882011055919362243049) (7111312163654787188196850393227006250000) := hBridge7.trans hBridge6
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
  have hInt20 : ((179922264312327318882011055919362243049 : Int) * 1137809946184765950111496062916321 + (1483624599432848698514062500000000 : Int) * 7111312163654787188196850393227006250000) * (7111312163654787188196850393227006250000 : Int) = (9452576010767631684594901680919362243049 : Int) * 7111312163654787188196850393227006250000 * 1137809946184765950111496062916321 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G009082P05U ^ 2) + (q11EdgeS005G009082Y ^ 2)) = N3.frac (9452576010767631684594901680919362243049) (7111312163654787188196850393227006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G009082P05LogArgument = N3.frac (9452576010767631684594901680919362243049) (7111312163654787188196850393227006250000) := by simp only [q11EdgeS005G009082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (7111312163654787188196850393227006250000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (7111312163654787188196850393227006250000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (9452576010767631684594901680919362243049 : Int) * 7111312163654787188196850393227006250000 = (9452576010767631684594901680919362243049 : Int) * 7111312163654787188196850393227006250000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G009082P05U ^ 2) + (q11EdgeS005G009082Y ^ 2)) = q11EdgeS005G009082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G009082P05AtanArgument_exact : q11EdgeS005G009082P05U / q11EdgeS005G009082Y = q11EdgeS005G009082P05AtanArgument := by
  have hBridge1 : q11EdgeS005G009082P05U = N3.frac (13413510514117000493) (84328596357669722500) := by simp only [q11EdgeS005G009082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G009082Y = N3.frac (38517847803750000) (33731438543067889) := by simp only [q11EdgeS005G009082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (84328596357669722500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (33731438543067889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (96294619509375000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (38517847803750000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (13413510514117000493 : Int) * 33731438543067889 * (96294619509375000000 : Int) = (13413510514117000493 : Int) * 84328596357669722500 * (38517847803750000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G009082P05U / q11EdgeS005G009082Y) = N3.frac (13413510514117000493) (96294619509375000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G009082P05AtanArgument = N3.frac (13413510514117000493) (96294619509375000000) := by simp only [q11EdgeS005G009082P05AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (96294619509375000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (96294619509375000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (13413510514117000493 : Int) * 96294619509375000000 = (13413510514117000493 : Int) * 96294619509375000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G009082P05U / q11EdgeS005G009082Y) = q11EdgeS005G009082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G009082P05LogK : Int := 0
def q11EdgeS005G009082P05LogDown : Rat := ((45672026647 : Rat) / 34359738368)
def q11EdgeS005G009082P05LogUp : Rat := ((1461504852705 : Rat) / 1099511627776)
def q11EdgeS005G009082P05LogY : Rat := ((11312288279 : Rat) / 80031765015)
theorem q11EdgeS005G009082P05LogK_exact : logRed q11EdgeS005G009082P05LogArgument = q11EdgeS005G009082P05LogK := by
  have hBridge1 : q11EdgeS005G009082P05LogArgument = N3.frac (9452576010767631684594901680919362243049) (7111312163654787188196850393227006250000) := by simp only [q11EdgeS005G009082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (7111312163654787188196850393227006250000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (189046766035295357899156557042379329449 : Int) * 9452576010767631684594901680919362243049 + (-251286806768447948272967128126072243549 : Int) * 7111312163654787188196850393227006250000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G009082P05LogArgument.num = (9452576010767631684594901680919362243049 : Int) ∧ q11EdgeS005G009082P05LogArgument.den = (7111312163654787188196850393227006250000 : Nat) := N3.canonical hInt2 (189046766035295357899156557042379329449) (-251286806768447948272967128126072243549) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 132 ≤ 9452576010767631684594901680919362243049 := by decide +kernel
  have hInt6 : (9452576010767631684594901680919362243049 : Nat) < 2 ^ (132 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 9452576010767631684594901680919362243049 = 132 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 7111312163654787188196850393227006250000 := by decide +kernel
  have hInt9 : (7111312163654787188196850393227006250000 : Nat) < 2 ^ (132 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 7111312163654787188196850393227006250000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (7111312163654787188196850393227006250000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (7111312163654787188196850393227006250000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9452576010767631684594901680919362243049 : Int) * 1 * (7111312163654787188196850393227006250000 : Int) = (9452576010767631684594901680919362243049 : Int) * 7111312163654787188196850393227006250000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G009082P05LogArgument / pow2z (0 : Int)) = N3.frac (9452576010767631684594901680919362243049) (7111312163654787188196850393227006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (7111312163654787188196850393227006250000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (9452576010767631684594901680919362243049 : Int) * 3 ≤ (4 : Int) * 7111312163654787188196850393227006250000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G009082P05LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (7111312163654787188196850393227006250000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 7111312163654787188196850393227006250000 ≤ (9452576010767631684594901680919362243049 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G009082P05LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (132 : Int) - 132 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G009082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G009082P05LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 9452576010767631684594901680919362243049 : Int) - (Nat.log2 7111312163654787188196850393227006250000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G009082P05LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS005G009082P05LogDown_exact : rdn (q11EdgeS005G009082P05LogArgument / pow2z q11EdgeS005G009082P05LogK) = q11EdgeS005G009082P05LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G009082P05LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G009082P05LogK]
  have hBridge8 : pow2z q11EdgeS005G009082P05LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082P05LogArgument = N3.frac (9452576010767631684594901680919362243049) (7111312163654787188196850393227006250000) := by simp only [q11EdgeS005G009082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (7111312163654787188196850393227006250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (7111312163654787188196850393227006250000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9452576010767631684594901680919362243049 : Int) * 1 * (7111312163654787188196850393227006250000 : Int) = (9452576010767631684594901680919362243049 : Int) * 7111312163654787188196850393227006250000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G009082P05LogArgument / pow2z q11EdgeS005G009082P05LogK) = N3.frac (9452576010767631684594901680919362243049) (7111312163654787188196850393227006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (7111312163654787188196850393227006250000 : Nat) := by decide +kernel
  have hInt17 : (1461504852704 : Int) * 7111312163654787188196850393227006250000 ≤ (9452576010767631684594901680919362243049 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (9452576010767631684594901680919362243049 : Int) * 1099511627776 < ((1461504852704 : Int)+1) * 7111312163654787188196850393227006250000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G009082P05LogArgument / pow2z q11EdgeS005G009082P05LogK)) = N3.frac (1461504852704) 1099511627776 := root129_rdn_cert (1461504852704 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G009082P05LogDown = N3.frac (45672026647) (34359738368) := by simp only [q11EdgeS005G009082P05LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1461504852704 : Int) * 34359738368 = (45672026647 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G009082P05LogArgument / pow2z q11EdgeS005G009082P05LogK)) = q11EdgeS005G009082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G009082P05LogUp_exact : rup (q11EdgeS005G009082P05LogArgument / pow2z q11EdgeS005G009082P05LogK) = q11EdgeS005G009082P05LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G009082P05LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G009082P05LogK]
  have hBridge8 : pow2z q11EdgeS005G009082P05LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082P05LogArgument = N3.frac (9452576010767631684594901680919362243049) (7111312163654787188196850393227006250000) := by simp only [q11EdgeS005G009082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (7111312163654787188196850393227006250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (7111312163654787188196850393227006250000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9452576010767631684594901680919362243049 : Int) * 1 * (7111312163654787188196850393227006250000 : Int) = (9452576010767631684594901680919362243049 : Int) * 7111312163654787188196850393227006250000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G009082P05LogArgument / pow2z q11EdgeS005G009082P05LogK) = N3.frac (9452576010767631684594901680919362243049) (7111312163654787188196850393227006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (7111312163654787188196850393227006250000 : Nat) := by decide +kernel
  have hInt17 : ((1461504852705 : Int)-1) * 7111312163654787188196850393227006250000 < (9452576010767631684594901680919362243049 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (9452576010767631684594901680919362243049 : Int) * 1099511627776 ≤ (1461504852705 : Int) * 7111312163654787188196850393227006250000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G009082P05LogArgument / pow2z q11EdgeS005G009082P05LogK)) = N3.frac (1461504852705) 1099511627776 := root129_rup_cert (1461504852705 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G009082P05LogUp = N3.frac (1461504852705) (1099511627776) := by simp only [q11EdgeS005G009082P05LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1461504852705 : Int) * 1099511627776 = (1461504852705 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G009082P05LogArgument / pow2z q11EdgeS005G009082P05LogK)) = q11EdgeS005G009082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G009082P05LogY_exact : logCoordinate q11EdgeS005G009082P05LogDown = q11EdgeS005G009082P05LogY := by
  have hBridge1 : q11EdgeS005G009082P05LogDown = N3.frac (45672026647) (34359738368) := by simp only [q11EdgeS005G009082P05LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((45672026647 : Int) * 1 - (1 : Int) * 34359738368) * (34359738368 : Int) = (11312288279 : Int) * 34359738368 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G009082P05LogDown - (1 : Rat)) = N3.frac (11312288279) (34359738368) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((45672026647 : Int) * 1 + (1 : Int) * 34359738368) * (34359738368 : Int) = (80031765015 : Int) * 34359738368 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G009082P05LogDown + (1 : Rat)) = N3.frac (80031765015) (34359738368) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (80031765015 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (80031765015 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (11312288279 : Int) * 34359738368 * (80031765015 : Int) = (11312288279 : Int) * 34359738368 * (80031765015 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G009082P05LogDown - (1 : Rat)) / (q11EdgeS005G009082P05LogDown + (1 : Rat))) = N3.frac (11312288279) (80031765015) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G009082P05LogDown = ((q11EdgeS005G009082P05LogDown - (1 : Rat)) / (q11EdgeS005G009082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G009082P05LogDown = N3.frac (11312288279) (80031765015) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G009082P05LogY = N3.frac (11312288279) (80031765015) := by simp only [q11EdgeS005G009082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (80031765015 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (80031765015 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (11312288279 : Int) * 80031765015 = (11312288279 : Int) * 80031765015 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G009082P05LogDown = q11EdgeS005G009082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G009082P05LogH0 : Rat := ((835665163036482083438034145830445503090900291791788663839057257629233174446999426030323992335265827211639146332 : Rat) / 830069916084532207419280587295006262377635334172495804329509854838467673740167511373152831405559431413798828125)
def q11EdgeS005G009082P05LogH1 : Rat := ((43723843509765536055849829922581216630410752459463810304688277496617822253962708719168527 : Rat) / 129595488890128588287104214759617325845004456944600738062475273093770578001026281717578125)
def q11EdgeS005G009082P05LogH2 : Rat := ((4105305722734445252385685402445370958391973533152475749682309032672 : Rat) / 20233224232356209435730548739079360944072481518116756315952408328125)
def q11EdgeS005G009082P05LogH3 : Rat := ((458403176107212621350463488869197789880895767 : Rat) / 3158932200054300199621896922132668158471398125)
def q11EdgeS005G009082P05LogH4 : Rat := ((7956403146726973832116 : Rat) / 70455917525577957452475)
def q11EdgeS005G009082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G009082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G009082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G009082P05LogP1 : Rat := ((127967866107200781841 : Rat) / 6405083411416177950225)
def q11EdgeS005G009082P05LogP2 : Rat := ((16375774756030466582940650239321675349281 : Rat) / 41025093507198703891193466521203482577550625)
def q11EdgeS005G009082P05LogP3 : Rat := ((2095572951381385296701804063085645460548501563286899957206321 : Rat) / 262769145874755966697799334273757934338603656079438393713667640625)
def q11EdgeS005G009082P05LogP4 : Rat := ((268165998860244687335643089083294579016950614866420421564550637286653053347216961 : Rat) / 1683058297274397250481872918956069166818239700579230364447730819399617896117224437890625)
def q11EdgeS005G009082P05LogP5 : Rat := ((34316630636651549617170417222584633862425138854577755511801873271241666286191525691106766260656005201 : Rat) / 10780128780318600096354293341493587823086173171071374082201426686213865892729448199651335472799473135244140625)
def q11EdgeS005G009082P05LogP6 : Rat := ((4391425994561289824500274959548675564163127076818698221458746130115343122293581696710450472892231949404434821098962355041 : Rat) / 69047624023748780670856410170770554626762017921695546714759581161105915241539195147979766303049956464845920524024532525254150390625)
theorem q11EdgeS005G009082P05LogH6_exact : hsum (q11EdgeS005G009082P05LogY ^ 2) 6 0 = q11EdgeS005G009082P05LogH6 := by
  have hBridge1 : q11EdgeS005G009082P05LogY = N3.frac (11312288279) (80031765015) := by simp only [q11EdgeS005G009082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (80031765015 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (80031765015 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6405083411416177950225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (11312288279 : Int) * (11312288279 : Int) * (6405083411416177950225 : Int) = (127967866107200781841 : Int) * 80031765015 * 80031765015 := by decide +kernel
  have hBridge6 : (q11EdgeS005G009082P05LogY * q11EdgeS005G009082P05LogY) = N3.frac (127967866107200781841) (6405083411416177950225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082P05LogY ^ 2) = (q11EdgeS005G009082P05LogY * q11EdgeS005G009082P05LogY) := pow_two q11EdgeS005G009082P05LogY
  have hBridge8 : (q11EdgeS005G009082P05LogY ^ 2) = N3.frac (127967866107200781841) (6405083411416177950225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082P05LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G009082P05LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G009082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G009082P05LogH5_exact : hsum (q11EdgeS005G009082P05LogY ^ 2) 5 1 = q11EdgeS005G009082P05LogH5 := by
  have hBridge1 : q11EdgeS005G009082P05LogY = N3.frac (11312288279) (80031765015) := by simp only [q11EdgeS005G009082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (80031765015 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (80031765015 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6405083411416177950225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (11312288279 : Int) * (11312288279 : Int) * (6405083411416177950225 : Int) = (127967866107200781841 : Int) * 80031765015 * 80031765015 := by decide +kernel
  have hBridge6 : (q11EdgeS005G009082P05LogY * q11EdgeS005G009082P05LogY) = N3.frac (127967866107200781841) (6405083411416177950225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082P05LogY ^ 2) = (q11EdgeS005G009082P05LogY * q11EdgeS005G009082P05LogY) := pow_two q11EdgeS005G009082P05LogY
  have hBridge8 : (q11EdgeS005G009082P05LogY ^ 2) = N3.frac (127967866107200781841) (6405083411416177950225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082P05LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G009082P05LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G009082P05LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G009082P05LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6405083411416177950225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (127967866107200781841 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6405083411416177950225 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G009082P05LogY ^ 2) * q11EdgeS005G009082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G009082P05LogY ^ 2) * q11EdgeS005G009082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G009082P05LogY ^ 2) * q11EdgeS005G009082P05LogH6)) = q11EdgeS005G009082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G009082P05LogY ^ 2) 5 0 q11EdgeS005G009082P05LogH6 q11EdgeS005G009082P05LogH5 q11EdgeS005G009082P05LogH6_exact hBridge32
theorem q11EdgeS005G009082P05LogH4_exact : hsum (q11EdgeS005G009082P05LogY ^ 2) 4 2 = q11EdgeS005G009082P05LogH4 := by
  have hBridge1 : q11EdgeS005G009082P05LogY = N3.frac (11312288279) (80031765015) := by simp only [q11EdgeS005G009082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (80031765015 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (80031765015 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6405083411416177950225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (11312288279 : Int) * (11312288279 : Int) * (6405083411416177950225 : Int) = (127967866107200781841 : Int) * 80031765015 * 80031765015 := by decide +kernel
  have hBridge6 : (q11EdgeS005G009082P05LogY * q11EdgeS005G009082P05LogY) = N3.frac (127967866107200781841) (6405083411416177950225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082P05LogY ^ 2) = (q11EdgeS005G009082P05LogY * q11EdgeS005G009082P05LogY) := pow_two q11EdgeS005G009082P05LogY
  have hBridge8 : (q11EdgeS005G009082P05LogY ^ 2) = N3.frac (127967866107200781841) (6405083411416177950225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082P05LogH4 = N3.frac (7956403146726973832116) (70455917525577957452475) := by simp only [q11EdgeS005G009082P05LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G009082P05LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G009082P05LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6405083411416177950225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (70455917525577957452475 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (127967866107200781841 : Int) * (1 : Int) * (70455917525577957452475 : Int) = (127967866107200781841 : Int) * 6405083411416177950225 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G009082P05LogY ^ 2) * q11EdgeS005G009082P05LogH5) = N3.frac (127967866107200781841) (70455917525577957452475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (70455917525577957452475 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (70455917525577957452475 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 70455917525577957452475 + (127967866107200781841 : Int) * 9) * (70455917525577957452475 : Int) = (7956403146726973832116 : Int) * 9 * 70455917525577957452475 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G009082P05LogY ^ 2) * q11EdgeS005G009082P05LogH5)) = N3.frac (7956403146726973832116) (70455917525577957452475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (70455917525577957452475 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (70455917525577957452475 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (7956403146726973832116 : Int) * 70455917525577957452475 = (7956403146726973832116 : Int) * 70455917525577957452475 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G009082P05LogY ^ 2) * q11EdgeS005G009082P05LogH5)) = q11EdgeS005G009082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G009082P05LogY ^ 2) 4 1 q11EdgeS005G009082P05LogH5 q11EdgeS005G009082P05LogH4 q11EdgeS005G009082P05LogH5_exact hBridge32
theorem q11EdgeS005G009082P05LogH3_exact : hsum (q11EdgeS005G009082P05LogY ^ 2) 3 3 = q11EdgeS005G009082P05LogH3 := by
  have hBridge1 : q11EdgeS005G009082P05LogY = N3.frac (11312288279) (80031765015) := by simp only [q11EdgeS005G009082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (80031765015 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (80031765015 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6405083411416177950225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (11312288279 : Int) * (11312288279 : Int) * (6405083411416177950225 : Int) = (127967866107200781841 : Int) * 80031765015 * 80031765015 := by decide +kernel
  have hBridge6 : (q11EdgeS005G009082P05LogY * q11EdgeS005G009082P05LogY) = N3.frac (127967866107200781841) (6405083411416177950225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082P05LogY ^ 2) = (q11EdgeS005G009082P05LogY * q11EdgeS005G009082P05LogY) := pow_two q11EdgeS005G009082P05LogY
  have hBridge8 : (q11EdgeS005G009082P05LogY ^ 2) = N3.frac (127967866107200781841) (6405083411416177950225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082P05LogH3 = N3.frac (458403176107212621350463488869197789880895767) (3158932200054300199621896922132668158471398125) := by simp only [q11EdgeS005G009082P05LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G009082P05LogH4 = N3.frac (7956403146726973832116) (70455917525577957452475) := by simp only [q11EdgeS005G009082P05LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6405083411416177950225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (70455917525577957452475 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (451276028579185742803128131733238308353056875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (127967866107200781841 : Int) * (7956403146726973832116 : Int) * (451276028579185742803128131733238308353056875 : Int) = (1018163932575268363905051019422783075405556 : Int) * 6405083411416177950225 * 70455917525577957452475 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G009082P05LogY ^ 2) * q11EdgeS005G009082P05LogH4) = N3.frac (1018163932575268363905051019422783075405556) (451276028579185742803128131733238308353056875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (451276028579185742803128131733238308353056875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (3158932200054300199621896922132668158471398125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 451276028579185742803128131733238308353056875 + (1018163932575268363905051019422783075405556 : Int) * 7) * (3158932200054300199621896922132668158471398125 : Int) = (458403176107212621350463488869197789880895767 : Int) * 7 * 451276028579185742803128131733238308353056875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G009082P05LogY ^ 2) * q11EdgeS005G009082P05LogH4)) = N3.frac (458403176107212621350463488869197789880895767) (3158932200054300199621896922132668158471398125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3158932200054300199621896922132668158471398125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3158932200054300199621896922132668158471398125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (458403176107212621350463488869197789880895767 : Int) * 3158932200054300199621896922132668158471398125 = (458403176107212621350463488869197789880895767 : Int) * 3158932200054300199621896922132668158471398125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G009082P05LogY ^ 2) * q11EdgeS005G009082P05LogH4)) = q11EdgeS005G009082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G009082P05LogY ^ 2) 3 2 q11EdgeS005G009082P05LogH4 q11EdgeS005G009082P05LogH3 q11EdgeS005G009082P05LogH4_exact hBridge32
theorem q11EdgeS005G009082P05LogH2_exact : hsum (q11EdgeS005G009082P05LogY ^ 2) 2 4 = q11EdgeS005G009082P05LogH2 := by
  have hBridge1 : q11EdgeS005G009082P05LogY = N3.frac (11312288279) (80031765015) := by simp only [q11EdgeS005G009082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (80031765015 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (80031765015 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6405083411416177950225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (11312288279 : Int) * (11312288279 : Int) * (6405083411416177950225 : Int) = (127967866107200781841 : Int) * 80031765015 * 80031765015 := by decide +kernel
  have hBridge6 : (q11EdgeS005G009082P05LogY * q11EdgeS005G009082P05LogY) = N3.frac (127967866107200781841) (6405083411416177950225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082P05LogY ^ 2) = (q11EdgeS005G009082P05LogY * q11EdgeS005G009082P05LogY) := pow_two q11EdgeS005G009082P05LogY
  have hBridge8 : (q11EdgeS005G009082P05LogY ^ 2) = N3.frac (127967866107200781841) (6405083411416177950225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082P05LogH2 = N3.frac (4105305722734445252385685402445370958391973533152475749682309032672) (20233224232356209435730548739079360944072481518116756315952408328125) := by simp only [q11EdgeS005G009082P05LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G009082P05LogH3 = N3.frac (458403176107212621350463488869197789880895767) (3158932200054300199621896922132668158471398125) := by simp only [q11EdgeS005G009082P05LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6405083411416177950225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3158932200054300199621896922132668158471398125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (20233224232356209435730548739079360944072481518116756315952408328125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (127967866107200781841 : Int) * (458403176107212621350463488869197789880895767 : Int) * (20233224232356209435730548739079360944072481518116756315952408328125 : Int) = (58660876263203365239575654629498769577477229529124486491827367047 : Int) * 6405083411416177950225 * 3158932200054300199621896922132668158471398125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G009082P05LogY ^ 2) * q11EdgeS005G009082P05LogH3) = N3.frac (58660876263203365239575654629498769577477229529124486491827367047) (20233224232356209435730548739079360944072481518116756315952408328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (20233224232356209435730548739079360944072481518116756315952408328125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (20233224232356209435730548739079360944072481518116756315952408328125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 20233224232356209435730548739079360944072481518116756315952408328125 + (58660876263203365239575654629498769577477229529124486491827367047 : Int) * 5) * (20233224232356209435730548739079360944072481518116756315952408328125 : Int) = (4105305722734445252385685402445370958391973533152475749682309032672 : Int) * 5 * 20233224232356209435730548739079360944072481518116756315952408328125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G009082P05LogY ^ 2) * q11EdgeS005G009082P05LogH3)) = N3.frac (4105305722734445252385685402445370958391973533152475749682309032672) (20233224232356209435730548739079360944072481518116756315952408328125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20233224232356209435730548739079360944072481518116756315952408328125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (20233224232356209435730548739079360944072481518116756315952408328125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (4105305722734445252385685402445370958391973533152475749682309032672 : Int) * 20233224232356209435730548739079360944072481518116756315952408328125 = (4105305722734445252385685402445370958391973533152475749682309032672 : Int) * 20233224232356209435730548739079360944072481518116756315952408328125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G009082P05LogY ^ 2) * q11EdgeS005G009082P05LogH3)) = q11EdgeS005G009082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G009082P05LogY ^ 2) 2 3 q11EdgeS005G009082P05LogH3 q11EdgeS005G009082P05LogH2 q11EdgeS005G009082P05LogH3_exact hBridge32
theorem q11EdgeS005G009082P05LogH1_exact : hsum (q11EdgeS005G009082P05LogY ^ 2) 1 5 = q11EdgeS005G009082P05LogH1 := by
  have hBridge1 : q11EdgeS005G009082P05LogY = N3.frac (11312288279) (80031765015) := by simp only [q11EdgeS005G009082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (80031765015 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (80031765015 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6405083411416177950225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (11312288279 : Int) * (11312288279 : Int) * (6405083411416177950225 : Int) = (127967866107200781841 : Int) * 80031765015 * 80031765015 := by decide +kernel
  have hBridge6 : (q11EdgeS005G009082P05LogY * q11EdgeS005G009082P05LogY) = N3.frac (127967866107200781841) (6405083411416177950225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082P05LogY ^ 2) = (q11EdgeS005G009082P05LogY * q11EdgeS005G009082P05LogY) := pow_two q11EdgeS005G009082P05LogY
  have hBridge8 : (q11EdgeS005G009082P05LogY ^ 2) = N3.frac (127967866107200781841) (6405083411416177950225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082P05LogH1 = N3.frac (43723843509765536055849829922581216630410752459463810304688277496617822253962708719168527) (129595488890128588287104214759617325845004456944600738062475273093770578001026281717578125) := by simp only [q11EdgeS005G009082P05LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G009082P05LogH2 = N3.frac (4105305722734445252385685402445370958391973533152475749682309032672) (20233224232356209435730548739079360944072481518116756315952408328125) := by simp only [q11EdgeS005G009082P05LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6405083411416177950225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (20233224232356209435730548739079360944072481518116756315952408328125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (129595488890128588287104214759617325845004456944600738062475273093770578001026281717578125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (127967866107200781841 : Int) * (4105305722734445252385685402445370958391973533152475749682309032672 : Int) * (129595488890128588287104214759617325845004456944600738062475273093770578001026281717578125 : Int) = (525347213056006626815091669375441348742600144596897617196519798694296253620614813309152 : Int) * 6405083411416177950225 * 20233224232356209435730548739079360944072481518116756315952408328125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G009082P05LogY ^ 2) * q11EdgeS005G009082P05LogH2) = N3.frac (525347213056006626815091669375441348742600144596897617196519798694296253620614813309152) (129595488890128588287104214759617325845004456944600738062475273093770578001026281717578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (129595488890128588287104214759617325845004456944600738062475273093770578001026281717578125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (129595488890128588287104214759617325845004456944600738062475273093770578001026281717578125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 129595488890128588287104214759617325845004456944600738062475273093770578001026281717578125 + (525347213056006626815091669375441348742600144596897617196519798694296253620614813309152 : Int) * 3) * (129595488890128588287104214759617325845004456944600738062475273093770578001026281717578125 : Int) = (43723843509765536055849829922581216630410752459463810304688277496617822253962708719168527 : Int) * 3 * 129595488890128588287104214759617325845004456944600738062475273093770578001026281717578125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G009082P05LogY ^ 2) * q11EdgeS005G009082P05LogH2)) = N3.frac (43723843509765536055849829922581216630410752459463810304688277496617822253962708719168527) (129595488890128588287104214759617325845004456944600738062475273093770578001026281717578125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (129595488890128588287104214759617325845004456944600738062475273093770578001026281717578125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (129595488890128588287104214759617325845004456944600738062475273093770578001026281717578125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (43723843509765536055849829922581216630410752459463810304688277496617822253962708719168527 : Int) * 129595488890128588287104214759617325845004456944600738062475273093770578001026281717578125 = (43723843509765536055849829922581216630410752459463810304688277496617822253962708719168527 : Int) * 129595488890128588287104214759617325845004456944600738062475273093770578001026281717578125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G009082P05LogY ^ 2) * q11EdgeS005G009082P05LogH2)) = q11EdgeS005G009082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G009082P05LogY ^ 2) 1 4 q11EdgeS005G009082P05LogH2 q11EdgeS005G009082P05LogH1 q11EdgeS005G009082P05LogH2_exact hBridge32
theorem q11EdgeS005G009082P05LogH0_exact : hsum (q11EdgeS005G009082P05LogY ^ 2) 0 6 = q11EdgeS005G009082P05LogH0 := by
  have hBridge1 : q11EdgeS005G009082P05LogY = N3.frac (11312288279) (80031765015) := by simp only [q11EdgeS005G009082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (80031765015 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (80031765015 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6405083411416177950225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (11312288279 : Int) * (11312288279 : Int) * (6405083411416177950225 : Int) = (127967866107200781841 : Int) * 80031765015 * 80031765015 := by decide +kernel
  have hBridge6 : (q11EdgeS005G009082P05LogY * q11EdgeS005G009082P05LogY) = N3.frac (127967866107200781841) (6405083411416177950225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082P05LogY ^ 2) = (q11EdgeS005G009082P05LogY * q11EdgeS005G009082P05LogY) := pow_two q11EdgeS005G009082P05LogY
  have hBridge8 : (q11EdgeS005G009082P05LogY ^ 2) = N3.frac (127967866107200781841) (6405083411416177950225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082P05LogH0 = N3.frac (835665163036482083438034145830445503090900291791788663839057257629233174446999426030323992335265827211639146332) (830069916084532207419280587295006262377635334172495804329509854838467673740167511373152831405559431413798828125) := by simp only [q11EdgeS005G009082P05LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G009082P05LogH1 = N3.frac (43723843509765536055849829922581216630410752459463810304688277496617822253962708719168527) (129595488890128588287104214759617325845004456944600738062475273093770578001026281717578125) := by simp only [q11EdgeS005G009082P05LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6405083411416177950225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (129595488890128588287104214759617325845004456944600738062475273093770578001026281717578125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (830069916084532207419280587295006262377635334172495804329509854838467673740167511373152831405559431413798828125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (127967866107200781841 : Int) * (43723843509765536055849829922581216630410752459463810304688277496617822253962708719168527 : Int) * (830069916084532207419280587295006262377635334172495804329509854838467673740167511373152831405559431413798828125 : Int) = (5595246951949876018753558535439240713264957619292859509547402790765500706831914657171160929706395797840318207 : Int) * 6405083411416177950225 * 129595488890128588287104214759617325845004456944600738062475273093770578001026281717578125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G009082P05LogY ^ 2) * q11EdgeS005G009082P05LogH1) = N3.frac (5595246951949876018753558535439240713264957619292859509547402790765500706831914657171160929706395797840318207) (830069916084532207419280587295006262377635334172495804329509854838467673740167511373152831405559431413798828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (830069916084532207419280587295006262377635334172495804329509854838467673740167511373152831405559431413798828125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (830069916084532207419280587295006262377635334172495804329509854838467673740167511373152831405559431413798828125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 830069916084532207419280587295006262377635334172495804329509854838467673740167511373152831405559431413798828125 + (5595246951949876018753558535439240713264957619292859509547402790765500706831914657171160929706395797840318207 : Int) * 1) * (830069916084532207419280587295006262377635334172495804329509854838467673740167511373152831405559431413798828125 : Int) = (835665163036482083438034145830445503090900291791788663839057257629233174446999426030323992335265827211639146332 : Int) * 1 * 830069916084532207419280587295006262377635334172495804329509854838467673740167511373152831405559431413798828125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G009082P05LogY ^ 2) * q11EdgeS005G009082P05LogH1)) = N3.frac (835665163036482083438034145830445503090900291791788663839057257629233174446999426030323992335265827211639146332) (830069916084532207419280587295006262377635334172495804329509854838467673740167511373152831405559431413798828125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (830069916084532207419280587295006262377635334172495804329509854838467673740167511373152831405559431413798828125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (830069916084532207419280587295006262377635334172495804329509854838467673740167511373152831405559431413798828125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (835665163036482083438034145830445503090900291791788663839057257629233174446999426030323992335265827211639146332 : Int) * 830069916084532207419280587295006262377635334172495804329509854838467673740167511373152831405559431413798828125 = (835665163036482083438034145830445503090900291791788663839057257629233174446999426030323992335265827211639146332 : Int) * 830069916084532207419280587295006262377635334172495804329509854838467673740167511373152831405559431413798828125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G009082P05LogY ^ 2) * q11EdgeS005G009082P05LogH1)) = q11EdgeS005G009082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G009082P05LogY ^ 2) 0 5 q11EdgeS005G009082P05LogH1 q11EdgeS005G009082P05LogH0 q11EdgeS005G009082P05LogH1_exact hBridge32
theorem q11EdgeS005G009082P05LogP0_exact : (q11EdgeS005G009082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G009082P05LogP0 := by
  have hBridge1 : q11EdgeS005G009082P05LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G009082P05LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G009082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G009082P05LogP1_exact : (q11EdgeS005G009082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G009082P05LogP1 := by
  have hBridge1 : q11EdgeS005G009082P05LogP1 = N3.frac (127967866107200781841) (6405083411416177950225) := by simp only [q11EdgeS005G009082P05LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G009082P05LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G009082P05LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G009082P05LogY = N3.frac (11312288279) (80031765015) := by simp only [q11EdgeS005G009082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (80031765015 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (80031765015 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6405083411416177950225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (11312288279 : Int) * (11312288279 : Int) * (6405083411416177950225 : Int) = (127967866107200781841 : Int) * 80031765015 * 80031765015 := by decide +kernel
  have hBridge8 : (q11EdgeS005G009082P05LogY * q11EdgeS005G009082P05LogY) = N3.frac (127967866107200781841) (6405083411416177950225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082P05LogY ^ 2) = (q11EdgeS005G009082P05LogY * q11EdgeS005G009082P05LogY) := pow_two q11EdgeS005G009082P05LogY
  have hBridge10 : (q11EdgeS005G009082P05LogY ^ 2) = N3.frac (127967866107200781841) (6405083411416177950225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6405083411416177950225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (6405083411416177950225 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (127967866107200781841 : Int) * (6405083411416177950225 : Int) = (127967866107200781841 : Int) * 1 * 6405083411416177950225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G009082P05LogP0 * (q11EdgeS005G009082P05LogY ^ 2)) = N3.frac (127967866107200781841) (6405083411416177950225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6405083411416177950225 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (6405083411416177950225 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (127967866107200781841 : Int) * 6405083411416177950225 = (127967866107200781841 : Int) * 6405083411416177950225 := by decide +kernel
  have hBridge19 : (q11EdgeS005G009082P05LogP0 * (q11EdgeS005G009082P05LogY ^ 2)) = q11EdgeS005G009082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082P05LogY ^ 2) 0 q11EdgeS005G009082P05LogP0 q11EdgeS005G009082P05LogP1 q11EdgeS005G009082P05LogP0_exact hBridge19
theorem q11EdgeS005G009082P05LogP2_exact : (q11EdgeS005G009082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G009082P05LogP2 := by
  have hBridge1 : q11EdgeS005G009082P05LogP2 = N3.frac (16375774756030466582940650239321675349281) (41025093507198703891193466521203482577550625) := by simp only [q11EdgeS005G009082P05LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G009082P05LogP1 = N3.frac (127967866107200781841) (6405083411416177950225) := by simp only [q11EdgeS005G009082P05LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G009082P05LogY = N3.frac (11312288279) (80031765015) := by simp only [q11EdgeS005G009082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (80031765015 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (80031765015 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6405083411416177950225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (11312288279 : Int) * (11312288279 : Int) * (6405083411416177950225 : Int) = (127967866107200781841 : Int) * 80031765015 * 80031765015 := by decide +kernel
  have hBridge8 : (q11EdgeS005G009082P05LogY * q11EdgeS005G009082P05LogY) = N3.frac (127967866107200781841) (6405083411416177950225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082P05LogY ^ 2) = (q11EdgeS005G009082P05LogY * q11EdgeS005G009082P05LogY) := pow_two q11EdgeS005G009082P05LogY
  have hBridge10 : (q11EdgeS005G009082P05LogY ^ 2) = N3.frac (127967866107200781841) (6405083411416177950225) := hBridge9.trans hBridge8
  have hInt11 : (6405083411416177950225 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6405083411416177950225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (41025093507198703891193466521203482577550625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (127967866107200781841 : Int) * (127967866107200781841 : Int) * (41025093507198703891193466521203482577550625 : Int) = (16375774756030466582940650239321675349281 : Int) * 6405083411416177950225 * 6405083411416177950225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G009082P05LogP1 * (q11EdgeS005G009082P05LogY ^ 2)) = N3.frac (16375774756030466582940650239321675349281) (41025093507198703891193466521203482577550625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (41025093507198703891193466521203482577550625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (41025093507198703891193466521203482577550625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (16375774756030466582940650239321675349281 : Int) * 41025093507198703891193466521203482577550625 = (16375774756030466582940650239321675349281 : Int) * 41025093507198703891193466521203482577550625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G009082P05LogP1 * (q11EdgeS005G009082P05LogY ^ 2)) = q11EdgeS005G009082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082P05LogY ^ 2) 1 q11EdgeS005G009082P05LogP1 q11EdgeS005G009082P05LogP2 q11EdgeS005G009082P05LogP1_exact hBridge19
theorem q11EdgeS005G009082P05LogP3_exact : (q11EdgeS005G009082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G009082P05LogP3 := by
  have hBridge1 : q11EdgeS005G009082P05LogP3 = N3.frac (2095572951381385296701804063085645460548501563286899957206321) (262769145874755966697799334273757934338603656079438393713667640625) := by simp only [q11EdgeS005G009082P05LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G009082P05LogP2 = N3.frac (16375774756030466582940650239321675349281) (41025093507198703891193466521203482577550625) := by simp only [q11EdgeS005G009082P05LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G009082P05LogY = N3.frac (11312288279) (80031765015) := by simp only [q11EdgeS005G009082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (80031765015 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (80031765015 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6405083411416177950225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (11312288279 : Int) * (11312288279 : Int) * (6405083411416177950225 : Int) = (127967866107200781841 : Int) * 80031765015 * 80031765015 := by decide +kernel
  have hBridge8 : (q11EdgeS005G009082P05LogY * q11EdgeS005G009082P05LogY) = N3.frac (127967866107200781841) (6405083411416177950225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082P05LogY ^ 2) = (q11EdgeS005G009082P05LogY * q11EdgeS005G009082P05LogY) := pow_two q11EdgeS005G009082P05LogY
  have hBridge10 : (q11EdgeS005G009082P05LogY ^ 2) = N3.frac (127967866107200781841) (6405083411416177950225) := hBridge9.trans hBridge8
  have hInt11 : (41025093507198703891193466521203482577550625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6405083411416177950225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (262769145874755966697799334273757934338603656079438393713667640625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (16375774756030466582940650239321675349281 : Int) * (127967866107200781841 : Int) * (262769145874755966697799334273757934338603656079438393713667640625 : Int) = (2095572951381385296701804063085645460548501563286899957206321 : Int) * 41025093507198703891193466521203482577550625 * 6405083411416177950225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G009082P05LogP2 * (q11EdgeS005G009082P05LogY ^ 2)) = N3.frac (2095572951381385296701804063085645460548501563286899957206321) (262769145874755966697799334273757934338603656079438393713667640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (262769145874755966697799334273757934338603656079438393713667640625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (262769145874755966697799334273757934338603656079438393713667640625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2095572951381385296701804063085645460548501563286899957206321 : Int) * 262769145874755966697799334273757934338603656079438393713667640625 = (2095572951381385296701804063085645460548501563286899957206321 : Int) * 262769145874755966697799334273757934338603656079438393713667640625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G009082P05LogP2 * (q11EdgeS005G009082P05LogY ^ 2)) = q11EdgeS005G009082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082P05LogY ^ 2) 2 q11EdgeS005G009082P05LogP2 q11EdgeS005G009082P05LogP3 q11EdgeS005G009082P05LogP2_exact hBridge19
theorem q11EdgeS005G009082P05LogP4_exact : (q11EdgeS005G009082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G009082P05LogP4 := by
  have hBridge1 : q11EdgeS005G009082P05LogP4 = N3.frac (268165998860244687335643089083294579016950614866420421564550637286653053347216961) (1683058297274397250481872918956069166818239700579230364447730819399617896117224437890625) := by simp only [q11EdgeS005G009082P05LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G009082P05LogP3 = N3.frac (2095572951381385296701804063085645460548501563286899957206321) (262769145874755966697799334273757934338603656079438393713667640625) := by simp only [q11EdgeS005G009082P05LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G009082P05LogY = N3.frac (11312288279) (80031765015) := by simp only [q11EdgeS005G009082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (80031765015 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (80031765015 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6405083411416177950225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (11312288279 : Int) * (11312288279 : Int) * (6405083411416177950225 : Int) = (127967866107200781841 : Int) * 80031765015 * 80031765015 := by decide +kernel
  have hBridge8 : (q11EdgeS005G009082P05LogY * q11EdgeS005G009082P05LogY) = N3.frac (127967866107200781841) (6405083411416177950225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082P05LogY ^ 2) = (q11EdgeS005G009082P05LogY * q11EdgeS005G009082P05LogY) := pow_two q11EdgeS005G009082P05LogY
  have hBridge10 : (q11EdgeS005G009082P05LogY ^ 2) = N3.frac (127967866107200781841) (6405083411416177950225) := hBridge9.trans hBridge8
  have hInt11 : (262769145874755966697799334273757934338603656079438393713667640625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6405083411416177950225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1683058297274397250481872918956069166818239700579230364447730819399617896117224437890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2095572951381385296701804063085645460548501563286899957206321 : Int) * (127967866107200781841 : Int) * (1683058297274397250481872918956069166818239700579230364447730819399617896117224437890625 : Int) = (268165998860244687335643089083294579016950614866420421564550637286653053347216961 : Int) * 262769145874755966697799334273757934338603656079438393713667640625 * 6405083411416177950225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G009082P05LogP3 * (q11EdgeS005G009082P05LogY ^ 2)) = N3.frac (268165998860244687335643089083294579016950614866420421564550637286653053347216961) (1683058297274397250481872918956069166818239700579230364447730819399617896117224437890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1683058297274397250481872918956069166818239700579230364447730819399617896117224437890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1683058297274397250481872918956069166818239700579230364447730819399617896117224437890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (268165998860244687335643089083294579016950614866420421564550637286653053347216961 : Int) * 1683058297274397250481872918956069166818239700579230364447730819399617896117224437890625 = (268165998860244687335643089083294579016950614866420421564550637286653053347216961 : Int) * 1683058297274397250481872918956069166818239700579230364447730819399617896117224437890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G009082P05LogP3 * (q11EdgeS005G009082P05LogY ^ 2)) = q11EdgeS005G009082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082P05LogY ^ 2) 3 q11EdgeS005G009082P05LogP3 q11EdgeS005G009082P05LogP4 q11EdgeS005G009082P05LogP3_exact hBridge19
theorem q11EdgeS005G009082P05LogP5_exact : (q11EdgeS005G009082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G009082P05LogP5 := by
  have hBridge1 : q11EdgeS005G009082P05LogP5 = N3.frac (34316630636651549617170417222584633862425138854577755511801873271241666286191525691106766260656005201) (10780128780318600096354293341493587823086173171071374082201426686213865892729448199651335472799473135244140625) := by simp only [q11EdgeS005G009082P05LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G009082P05LogP4 = N3.frac (268165998860244687335643089083294579016950614866420421564550637286653053347216961) (1683058297274397250481872918956069166818239700579230364447730819399617896117224437890625) := by simp only [q11EdgeS005G009082P05LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G009082P05LogY = N3.frac (11312288279) (80031765015) := by simp only [q11EdgeS005G009082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (80031765015 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (80031765015 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6405083411416177950225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (11312288279 : Int) * (11312288279 : Int) * (6405083411416177950225 : Int) = (127967866107200781841 : Int) * 80031765015 * 80031765015 := by decide +kernel
  have hBridge8 : (q11EdgeS005G009082P05LogY * q11EdgeS005G009082P05LogY) = N3.frac (127967866107200781841) (6405083411416177950225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082P05LogY ^ 2) = (q11EdgeS005G009082P05LogY * q11EdgeS005G009082P05LogY) := pow_two q11EdgeS005G009082P05LogY
  have hBridge10 : (q11EdgeS005G009082P05LogY ^ 2) = N3.frac (127967866107200781841) (6405083411416177950225) := hBridge9.trans hBridge8
  have hInt11 : (1683058297274397250481872918956069166818239700579230364447730819399617896117224437890625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6405083411416177950225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (10780128780318600096354293341493587823086173171071374082201426686213865892729448199651335472799473135244140625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (268165998860244687335643089083294579016950614866420421564550637286653053347216961 : Int) * (127967866107200781841 : Int) * (10780128780318600096354293341493587823086173171071374082201426686213865892729448199651335472799473135244140625 : Int) = (34316630636651549617170417222584633862425138854577755511801873271241666286191525691106766260656005201 : Int) * 1683058297274397250481872918956069166818239700579230364447730819399617896117224437890625 * 6405083411416177950225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G009082P05LogP4 * (q11EdgeS005G009082P05LogY ^ 2)) = N3.frac (34316630636651549617170417222584633862425138854577755511801873271241666286191525691106766260656005201) (10780128780318600096354293341493587823086173171071374082201426686213865892729448199651335472799473135244140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10780128780318600096354293341493587823086173171071374082201426686213865892729448199651335472799473135244140625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (10780128780318600096354293341493587823086173171071374082201426686213865892729448199651335472799473135244140625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (34316630636651549617170417222584633862425138854577755511801873271241666286191525691106766260656005201 : Int) * 10780128780318600096354293341493587823086173171071374082201426686213865892729448199651335472799473135244140625 = (34316630636651549617170417222584633862425138854577755511801873271241666286191525691106766260656005201 : Int) * 10780128780318600096354293341493587823086173171071374082201426686213865892729448199651335472799473135244140625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G009082P05LogP4 * (q11EdgeS005G009082P05LogY ^ 2)) = q11EdgeS005G009082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082P05LogY ^ 2) 4 q11EdgeS005G009082P05LogP4 q11EdgeS005G009082P05LogP5 q11EdgeS005G009082P05LogP4_exact hBridge19
theorem q11EdgeS005G009082P05LogP6_exact : (q11EdgeS005G009082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G009082P05LogP6 := by
  have hBridge1 : q11EdgeS005G009082P05LogP6 = N3.frac (4391425994561289824500274959548675564163127076818698221458746130115343122293581696710450472892231949404434821098962355041) (69047624023748780670856410170770554626762017921695546714759581161105915241539195147979766303049956464845920524024532525254150390625) := by simp only [q11EdgeS005G009082P05LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G009082P05LogP5 = N3.frac (34316630636651549617170417222584633862425138854577755511801873271241666286191525691106766260656005201) (10780128780318600096354293341493587823086173171071374082201426686213865892729448199651335472799473135244140625) := by simp only [q11EdgeS005G009082P05LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G009082P05LogY = N3.frac (11312288279) (80031765015) := by simp only [q11EdgeS005G009082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (80031765015 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (80031765015 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6405083411416177950225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (11312288279 : Int) * (11312288279 : Int) * (6405083411416177950225 : Int) = (127967866107200781841 : Int) * 80031765015 * 80031765015 := by decide +kernel
  have hBridge8 : (q11EdgeS005G009082P05LogY * q11EdgeS005G009082P05LogY) = N3.frac (127967866107200781841) (6405083411416177950225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082P05LogY ^ 2) = (q11EdgeS005G009082P05LogY * q11EdgeS005G009082P05LogY) := pow_two q11EdgeS005G009082P05LogY
  have hBridge10 : (q11EdgeS005G009082P05LogY ^ 2) = N3.frac (127967866107200781841) (6405083411416177950225) := hBridge9.trans hBridge8
  have hInt11 : (10780128780318600096354293341493587823086173171071374082201426686213865892729448199651335472799473135244140625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6405083411416177950225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (69047624023748780670856410170770554626762017921695546714759581161105915241539195147979766303049956464845920524024532525254150390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (34316630636651549617170417222584633862425138854577755511801873271241666286191525691106766260656005201 : Int) * (127967866107200781841 : Int) * (69047624023748780670856410170770554626762017921695546714759581161105915241539195147979766303049956464845920524024532525254150390625 : Int) = (4391425994561289824500274959548675564163127076818698221458746130115343122293581696710450472892231949404434821098962355041 : Int) * 10780128780318600096354293341493587823086173171071374082201426686213865892729448199651335472799473135244140625 * 6405083411416177950225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G009082P05LogP5 * (q11EdgeS005G009082P05LogY ^ 2)) = N3.frac (4391425994561289824500274959548675564163127076818698221458746130115343122293581696710450472892231949404434821098962355041) (69047624023748780670856410170770554626762017921695546714759581161105915241539195147979766303049956464845920524024532525254150390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (69047624023748780670856410170770554626762017921695546714759581161105915241539195147979766303049956464845920524024532525254150390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (69047624023748780670856410170770554626762017921695546714759581161105915241539195147979766303049956464845920524024532525254150390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4391425994561289824500274959548675564163127076818698221458746130115343122293581696710450472892231949404434821098962355041 : Int) * 69047624023748780670856410170770554626762017921695546714759581161105915241539195147979766303049956464845920524024532525254150390625 = (4391425994561289824500274959548675564163127076818698221458746130115343122293581696710450472892231949404434821098962355041 : Int) * 69047624023748780670856410170770554626762017921695546714759581161105915241539195147979766303049956464845920524024532525254150390625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G009082P05LogP5 * (q11EdgeS005G009082P05LogY ^ 2)) = q11EdgeS005G009082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082P05LogY ^ 2) 5 q11EdgeS005G009082P05LogP5 q11EdgeS005G009082P05LogP6 q11EdgeS005G009082P05LogP5_exact hBridge19
def q11EdgeS005G009082P05LogPositive : QI := ⟨((312921580387 : Rat) / 1099511627776), ((312921580429 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G009082P05LogPositive_exact : logPos q11EdgeS005G009082P05LogArgument q11EdgeS005G009082P05LogK = q11EdgeS005G009082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G009082P05LogArgument q11EdgeS005G009082P05LogK q11EdgeS005G009082P05LogDown q11EdgeS005G009082P05LogUp q11EdgeS005G009082P05LogY q11EdgeS005G009082P05LogH0 q11EdgeS005G009082P05LogP6 q11EdgeS005G009082P05LogPositive
    q11EdgeS005G009082P05LogDown_exact q11EdgeS005G009082P05LogUp_exact q11EdgeS005G009082P05LogY_exact q11EdgeS005G009082P05LogH0_exact q11EdgeS005G009082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G009082P05LogDown = N3.frac (45672026647) (34359738368) := by simp only [q11EdgeS005G009082P05LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G009082P05LogUp = N3.frac (1461504852705) (1099511627776) := by simp only [q11EdgeS005G009082P05LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G009082P05LogY = N3.frac (11312288279) (80031765015) := by simp only [q11EdgeS005G009082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G009082P05LogH0 = N3.frac (835665163036482083438034145830445503090900291791788663839057257629233174446999426030323992335265827211639146332) (830069916084532207419280587295006262377635334172495804329509854838467673740167511373152831405559431413798828125) := by simp only [q11EdgeS005G009082P05LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G009082P05LogP6 = N3.frac (4391425994561289824500274959548675564163127076818698221458746130115343122293581696710450472892231949404434821098962355041) (69047624023748780670856410170770554626762017921695546714759581161105915241539195147979766303049956464845920524024532525254150390625) := by simp only [q11EdgeS005G009082P05LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (34359738368 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 34359738368 < (45672026647 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G009082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (80031765015 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 80031765015 ≤ (11312288279 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G009082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (80031765015 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (830069916084532207419280587295006262377635334172495804329509854838467673740167511373152831405559431413798828125 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (66431960470098050500379103542745135673560346255854183688172752332559005647446772436953507382731644579526157040982373046875 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11312288279 : Int) * (835665163036482083438034145830445503090900291791788663839057257629233174446999426030323992335265827211639146332 : Int) * (66431960470098050500379103542745135673560346255854183688172752332559005647446772436953507382731644579526157040982373046875 : Int) = (9453285228986220321869573690679525385963449642393930810391638557889057767054753913802561597066713455515464767429049442628 : Int) * 80031765015 * 830069916084532207419280587295006262377635334172495804329509854838467673740167511373152831405559431413798828125 := by decide +kernel
  have hBridge21 : (q11EdgeS005G009082P05LogY * q11EdgeS005G009082P05LogH0) = N3.frac (9453285228986220321869573690679525385963449642393930810391638557889057767054753913802561597066713455515464767429049442628) (66431960470098050500379103542745135673560346255854183688172752332559005647446772436953507382731644579526157040982373046875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (66431960470098050500379103542745135673560346255854183688172752332559005647446772436953507382731644579526157040982373046875 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (66431960470098050500379103542745135673560346255854183688172752332559005647446772436953507382731644579526157040982373046875 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (9453285228986220321869573690679525385963449642393930810391638557889057767054753913802561597066713455515464767429049442628 : Int) * (66431960470098050500379103542745135673560346255854183688172752332559005647446772436953507382731644579526157040982373046875 : Int) = (18906570457972440643739147381359050771926899284787861620783277115778115534109507827605123194133426911030929534858098885256 : Int) * 1 * 66431960470098050500379103542745135673560346255854183688172752332559005647446772436953507382731644579526157040982373046875 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G009082P05LogY * q11EdgeS005G009082P05LogH0)) = N3.frac (18906570457972440643739147381359050771926899284787861620783277115778115534109507827605123194133426911030929534858098885256) (66431960470098050500379103542745135673560346255854183688172752332559005647446772436953507382731644579526157040982373046875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (80031765015 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (69047624023748780670856410170770554626762017921695546714759581161105915241539195147979766303049956464845920524024532525254150390625 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (5526003220712731194042754277593565049370238848636356665047594031705449466137371832995344808740309393600528819560097049156364717215970458984375 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11312288279 : Int) * (4391425994561289824500274959548675564163127076818698221458746130115343122293581696710450472892231949404434821098962355041 : Int) * (5526003220712731194042754277593565049370238848636356665047594031705449466137371832995344808740309393600528819560097049156364717215970458984375 : Int) = (49677076806371596628816427457179681714456254875083692498645920129740404920384947824626561741308802711397109057337253747992540864439 : Int) * 80031765015 * 69047624023748780670856410170770554626762017921695546714759581161105915241539195147979766303049956464845920524024532525254150390625 := by decide +kernel
  have hBridge31 : (q11EdgeS005G009082P05LogY * q11EdgeS005G009082P05LogP6) = N3.frac (49677076806371596628816427457179681714456254875083692498645920129740404920384947824626561741308802711397109057337253747992540864439) (5526003220712731194042754277593565049370238848636356665047594031705449466137371832995344808740309393600528819560097049156364717215970458984375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (80031765015 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (80031765015 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (6405083411416177950225 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (11312288279 : Int) * (11312288279 : Int) * (6405083411416177950225 : Int) = (127967866107200781841 : Int) * 80031765015 * 80031765015 := by decide +kernel
  have hBridge36 : (q11EdgeS005G009082P05LogY * q11EdgeS005G009082P05LogY) = N3.frac (127967866107200781841) (6405083411416177950225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G009082P05LogY ^ 2) = (q11EdgeS005G009082P05LogY * q11EdgeS005G009082P05LogY) := pow_two q11EdgeS005G009082P05LogY
  have hBridge38 : (q11EdgeS005G009082P05LogY ^ 2) = N3.frac (127967866107200781841) (6405083411416177950225) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (6405083411416177950225 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (6405083411416177950225 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 6405083411416177950225 - (127967866107200781841 : Int) * 1) * (6405083411416177950225 : Int) = (6277115545308977168384 : Int) * 1 * 6405083411416177950225 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G009082P05LogY ^ 2)) = N3.frac (6277115545308977168384) (6405083411416177950225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (5526003220712731194042754277593565049370238848636356665047594031705449466137371832995344808740309393600528819560097049156364717215970458984375 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (6405083411416177950225 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (5415598594444207006576278134906179647283135450711836675898636602224838475663230356852274830926584215949770020483053899045611870617600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (6277115545308977168384 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (49677076806371596628816427457179681714456254875083692498645920129740404920384947824626561741308802711397109057337253747992540864439 : Int) * 6405083411416177950225 * (5415598594444207006576278134906179647283135450711836675898636602224838475663230356852274830926584215949770020483053899045611870617600000000000 : Int) = (49677076806371596628816427457179681714456254875083692498645920129740404920384947824626561741308802711397109057337253747992540864439 : Int) * 5526003220712731194042754277593565049370238848636356665047594031705449466137371832995344808740309393600528819560097049156364717215970458984375 * (6277115545308977168384 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G009082P05LogY * q11EdgeS005G009082P05LogP6) / ((1 : Rat) - (q11EdgeS005G009082P05LogY ^ 2))) = N3.frac (49677076806371596628816427457179681714456254875083692498645920129740404920384947824626561741308802711397109057337253747992540864439) (5415598594444207006576278134906179647283135450711836675898636602224838475663230356852274830926584215949770020483053899045611870617600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (5415598594444207006576278134906179647283135450711836675898636602224838475663230356852274830926584215949770020483053899045611870617600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (2707799297222103503288139067453089823641567725355918337949318301112419237831615178426137415463292107974885010241526949522805935308800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (49677076806371596628816427457179681714456254875083692498645920129740404920384947824626561741308802711397109057337253747992540864439 : Int) * (2707799297222103503288139067453089823641567725355918337949318301112419237831615178426137415463292107974885010241526949522805935308800000000000 : Int) = (49677076806371596628816427457179681714456254875083692498645920129740404920384947824626561741308802711397109057337253747992540864439 : Int) * 1 * 5415598594444207006576278134906179647283135450711836675898636602224838475663230356852274830926584215949770020483053899045611870617600000000000 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G009082P05LogY * q11EdgeS005G009082P05LogP6) / ((1 : Rat) - (q11EdgeS005G009082P05LogY ^ 2)))) = N3.frac (49677076806371596628816427457179681714456254875083692498645920129740404920384947824626561741308802711397109057337253747992540864439) (2707799297222103503288139067453089823641567725355918337949318301112419237831615178426137415463292107974885010241526949522805935308800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS005G009082P05LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G009082P05LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS005G009082P05LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G009082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1461504852705 : Int) * 34359738368 - (45672026647 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 34359738368 := by decide +kernel
  have hBridge70 : (q11EdgeS005G009082P05LogUp - q11EdgeS005G009082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1461504852704 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (45672026647 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 34359738368 * (1461504852704 : Int) = (1 : Int) * 1099511627776 * (45672026647 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G009082P05LogUp - q11EdgeS005G009082P05LogDown) / q11EdgeS005G009082P05LogDown) = N3.frac (1) (1461504852704) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (66431960470098050500379103542745135673560346255854183688172752332559005647446772436953507382731644579526157040982373046875 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (2707799297222103503288139067453089823641567725355918337949318301112419237831615178426137415463292107974885010241526949522805935308800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (69500181962033989917728902731295972140133571617468570674032503061885427104344789579604193663557830771355381929532525037752019006259200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((18906570457972440643739147381359050771926899284787861620783277115778115534109507827605123194133426911030929534858098885256 : Int) * 2707799297222103503288139067453089823641567725355918337949318301112419237831615178426137415463292107974885010241526949522805935308800000000000 - (49677076806371596628816427457179681714456254875083692498645920129740404920384947824626561741308802711397109057337253747992540864439 : Int) * 66431960470098050500379103542745135673560346255854183688172752332559005647446772436953507382731644579526157040982373046875) * (69500181962033989917728902731295972140133571617468570674032503061885427104344789579604193663557830771355381929532525037752019006259200000000000 : Int) = (19779787887094667520363415643291541149053947702214177949469937250737691309559642604297462742347968425301141984859132931480260240690835752303783 : Int) * 66431960470098050500379103542745135673560346255854183688172752332559005647446772436953507382731644579526157040982373046875 * 2707799297222103503288139067453089823641567725355918337949318301112419237831615178426137415463292107974885010241526949522805935308800000000000 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G009082P05LogY * q11EdgeS005G009082P05LogH0)) - ((2 : Rat) * ((q11EdgeS005G009082P05LogY * q11EdgeS005G009082P05LogP6) / ((1 : Rat) - (q11EdgeS005G009082P05LogY ^ 2))))) = N3.frac (19779787887094667520363415643291541149053947702214177949469937250737691309559642604297462742347968425301141984859132931480260240690835752303783) (69500181962033989917728902731295972140133571617468570674032503061885427104344789579604193663557830771355381929532525037752019006259200000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G009082P05LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (69500181962033989917728902731295972140133571617468570674032503061885427104344789579604193663557830771355381929532525037752019006259200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (69500181962033989917728902731295972140133571617468570674032503061885427104344789579604193663557830771355381929532525037752019006259200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((19779787887094667520363415643291541149053947702214177949469937250737691309559642604297462742347968425301141984859132931480260240690835752303783 : Int) * 1 + (0 : Int) * 69500181962033989917728902731295972140133571617468570674032503061885427104344789579604193663557830771355381929532525037752019006259200000000000) * (69500181962033989917728902731295972140133571617468570674032503061885427104344789579604193663557830771355381929532525037752019006259200000000000 : Int) = (19779787887094667520363415643291541149053947702214177949469937250737691309559642604297462742347968425301141984859132931480260240690835752303783 : Int) * 69500181962033989917728902731295972140133571617468570674032503061885427104344789579604193663557830771355381929532525037752019006259200000000000 * 1 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G009082P05LogY * q11EdgeS005G009082P05LogH0)) - ((2 : Rat) * ((q11EdgeS005G009082P05LogY * q11EdgeS005G009082P05LogP6) / ((1 : Rat) - (q11EdgeS005G009082P05LogY ^ 2))))) + ((q11EdgeS005G009082P05LogK : Rat) * L2.lo)) = N3.frac (19779787887094667520363415643291541149053947702214177949469937250737691309559642604297462742347968425301141984859132931480260240690835752303783) (69500181962033989917728902731295972140133571617468570674032503061885427104344789579604193663557830771355381929532525037752019006259200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (66431960470098050500379103542745135673560346255854183688172752332559005647446772436953507382731644579526157040982373046875 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (2707799297222103503288139067453089823641567725355918337949318301112419237831615178426137415463292107974885010241526949522805935308800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (41700109177220393950637341638777583284080142970481142404419501837131256262606873747762516198134698462813229157719515022651211403755520000000000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((18906570457972440643739147381359050771926899284787861620783277115778115534109507827605123194133426911030929534858098885256 : Int) * 2707799297222103503288139067453089823641567725355918337949318301112419237831615178426137415463292107974885010241526949522805935308800000000000 + (49677076806371596628816427457179681714456254875083692498645920129740404920384947824626561741308802711397109057337253747992540864439 : Int) * 66431960470098050500379103542745135673560346255854183688172752332559005647446772436953507382731644579526157040982373046875) * (41700109177220393950637341638777583284080142970481142404419501837131256262606873747762516198134698462813229157719515022651211403755520000000000 : Int) = (11867872733786854477854294562142470655113502818133759419834540079400909125731790034126334038407279156812996314426510717854143559852671710006991 : Int) * 66431960470098050500379103542745135673560346255854183688172752332559005647446772436953507382731644579526157040982373046875 * 2707799297222103503288139067453089823641567725355918337949318301112419237831615178426137415463292107974885010241526949522805935308800000000000 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G009082P05LogY * q11EdgeS005G009082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G009082P05LogY * q11EdgeS005G009082P05LogP6) / ((1 : Rat) - (q11EdgeS005G009082P05LogY ^ 2))))) = N3.frac (11867872733786854477854294562142470655113502818133759419834540079400909125731790034126334038407279156812996314426510717854143559852671710006991) (41700109177220393950637341638777583284080142970481142404419501837131256262606873747762516198134698462813229157719515022651211403755520000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (41700109177220393950637341638777583284080142970481142404419501837131256262606873747762516198134698462813229157719515022651211403755520000000000 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1461504852704 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (41700109177220393950637341638777583284080142970481142404419501837131256262606873747762516198134698462813229157719515022651211403755520000000000 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((11867872733786854477854294562142470655113502818133759419834540079400909125731790034126334038407279156812996314426510717854143559852671710006991 : Int) * 1461504852704 + (1 : Int) * 41700109177220393950637341638777583284080142970481142404419501837131256262606873747762516198134698462813229157719515022651211403755520000000000) * (41700109177220393950637341638777583284080142970481142404419501837131256262606873747762516198134698462813229157719515022651211403755520000000000 : Int) = (11867872733815386787617118153423719123645291627711861881739673056149456989058454898650940357759026110421129011287846769420901502247551710006991 : Int) * 41700109177220393950637341638777583284080142970481142404419501837131256262606873747762516198134698462813229157719515022651211403755520000000000 * 1461504852704 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G009082P05LogY * q11EdgeS005G009082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G009082P05LogY * q11EdgeS005G009082P05LogP6) / ((1 : Rat) - (q11EdgeS005G009082P05LogY ^ 2))))) + ((q11EdgeS005G009082P05LogUp - q11EdgeS005G009082P05LogDown) / q11EdgeS005G009082P05LogDown)) = N3.frac (11867872733815386787617118153423719123645291627711861881739673056149456989058454898650940357759026110421129011287846769420901502247551710006991) (41700109177220393950637341638777583284080142970481142404419501837131256262606873747762516198134698462813229157719515022651211403755520000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G009082P05LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (41700109177220393950637341638777583284080142970481142404419501837131256262606873747762516198134698462813229157719515022651211403755520000000000 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (41700109177220393950637341638777583284080142970481142404419501837131256262606873747762516198134698462813229157719515022651211403755520000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((11867872733815386787617118153423719123645291627711861881739673056149456989058454898650940357759026110421129011287846769420901502247551710006991 : Int) * 1 + (0 : Int) * 41700109177220393950637341638777583284080142970481142404419501837131256262606873747762516198134698462813229157719515022651211403755520000000000) * (41700109177220393950637341638777583284080142970481142404419501837131256262606873747762516198134698462813229157719515022651211403755520000000000 : Int) = (11867872733815386787617118153423719123645291627711861881739673056149456989058454898650940357759026110421129011287846769420901502247551710006991 : Int) * 41700109177220393950637341638777583284080142970481142404419501837131256262606873747762516198134698462813229157719515022651211403755520000000000 * 1 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G009082P05LogY * q11EdgeS005G009082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G009082P05LogY * q11EdgeS005G009082P05LogP6) / ((1 : Rat) - (q11EdgeS005G009082P05LogY ^ 2))))) + ((q11EdgeS005G009082P05LogUp - q11EdgeS005G009082P05LogDown) / q11EdgeS005G009082P05LogDown)) + ((q11EdgeS005G009082P05LogK : Rat) * L2.hi)) = N3.frac (11867872733815386787617118153423719123645291627711861881739673056149456989058454898650940357759026110421129011287846769420901502247551710006991) (41700109177220393950637341638777583284080142970481142404419501837131256262606873747762516198134698462813229157719515022651211403755520000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (69500181962033989917728902731295972140133571617468570674032503061885427104344789579604193663557830771355381929532525037752019006259200000000000 : Nat) := by decide +kernel
  have hInt113 : (312921580387 : Int) * 69500181962033989917728902731295972140133571617468570674032503061885427104344789579604193663557830771355381929532525037752019006259200000000000 ≤ (19779787887094667520363415643291541149053947702214177949469937250737691309559642604297462742347968425301141984859132931480260240690835752303783 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (19779787887094667520363415643291541149053947702214177949469937250737691309559642604297462742347968425301141984859132931480260240690835752303783 : Int) * 1099511627776 < ((312921580387 : Int)+1) * 69500181962033989917728902731295972140133571617468570674032503061885427104344789579604193663557830771355381929532525037752019006259200000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G009082P05LogY * q11EdgeS005G009082P05LogH0)) - ((2 : Rat) * ((q11EdgeS005G009082P05LogY * q11EdgeS005G009082P05LogP6) / ((1 : Rat) - (q11EdgeS005G009082P05LogY ^ 2))))) + ((q11EdgeS005G009082P05LogK : Rat) * L2.lo))) = N3.frac (312921580387) 1099511627776 := root129_rdn_cert (312921580387 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (41700109177220393950637341638777583284080142970481142404419501837131256262606873747762516198134698462813229157719515022651211403755520000000000 : Nat) := by decide +kernel
  have hInt117 : ((312921580429 : Int)-1) * 41700109177220393950637341638777583284080142970481142404419501837131256262606873747762516198134698462813229157719515022651211403755520000000000 < (11867872733815386787617118153423719123645291627711861881739673056149456989058454898650940357759026110421129011287846769420901502247551710006991 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (11867872733815386787617118153423719123645291627711861881739673056149456989058454898650940357759026110421129011287846769420901502247551710006991 : Int) * 1099511627776 ≤ (312921580429 : Int) * 41700109177220393950637341638777583284080142970481142404419501837131256262606873747762516198134698462813229157719515022651211403755520000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G009082P05LogY * q11EdgeS005G009082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G009082P05LogY * q11EdgeS005G009082P05LogP6) / ((1 : Rat) - (q11EdgeS005G009082P05LogY ^ 2))))) + ((q11EdgeS005G009082P05LogUp - q11EdgeS005G009082P05LogDown) / q11EdgeS005G009082P05LogDown)) + ((q11EdgeS005G009082P05LogK : Rat) * L2.hi))) = N3.frac (312921580429) 1099511627776 := root129_rup_cert (312921580429 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G009082P05LogPositive.lo = N3.frac (312921580387) (1099511627776) := by simp only [q11EdgeS005G009082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G009082P05LogPositive.hi = N3.frac (312921580429) (1099511627776) := by simp only [q11EdgeS005G009082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (312921580387 : Int) * 1099511627776 = (312921580387 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G009082P05LogY * q11EdgeS005G009082P05LogH0)) - ((2 : Rat) * ((q11EdgeS005G009082P05LogY * q11EdgeS005G009082P05LogP6) / ((1 : Rat) - (q11EdgeS005G009082P05LogY ^ 2))))) + ((q11EdgeS005G009082P05LogK : Rat) * L2.lo))) = q11EdgeS005G009082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (312921580429 : Int) * 1099511627776 = (312921580429 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G009082P05LogY * q11EdgeS005G009082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G009082P05LogY * q11EdgeS005G009082P05LogP6) / ((1 : Rat) - (q11EdgeS005G009082P05LogY ^ 2))))) + ((q11EdgeS005G009082P05LogUp - q11EdgeS005G009082P05LogDown) / q11EdgeS005G009082P05LogDown)) + ((q11EdgeS005G009082P05LogK : Rat) * L2.hi))) = q11EdgeS005G009082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G009082P05LogValue : QI := ⟨((312921580387 : Rat) / 1099511627776), ((312921580429 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G009082P05LogValue_exact : logI q11EdgeS005G009082P05LogArgument = q11EdgeS005G009082P05LogValue := by
  refine q11LogI082_exact q11EdgeS005G009082P05LogArgument q11EdgeS005G009082P05LogK q11EdgeS005G009082P05LogPositive q11EdgeS005G009082P05LogValue q11EdgeS005G009082P05LogK_exact q11EdgeS005G009082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G009082P05LogArgument = N3.frac (9452576010767631684594901680919362243049) (7111312163654787188196850393227006250000) := by simp only [q11EdgeS005G009082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (7111312163654787188196850393227006250000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 7111312163654787188196850393227006250000 < (9452576010767631684594901680919362243049 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G009082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G009082P05LogPositive.lo = N3.frac (312921580387) (1099511627776) := by simp only [q11EdgeS005G009082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G009082P05LogPositive.hi = N3.frac (312921580429) (1099511627776) := by simp only [q11EdgeS005G009082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G009082P05LogValue.lo = N3.frac (312921580387) (1099511627776) := by simp only [q11EdgeS005G009082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G009082P05LogValue.hi = N3.frac (312921580429) (1099511627776) := by simp only [q11EdgeS005G009082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (312921580387 : Int) * 1099511627776 = (312921580387 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G009082P05LogPositive.lo = q11EdgeS005G009082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (312921580429 : Int) * 1099511627776 = (312921580429 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G009082P05LogPositive.hi = q11EdgeS005G009082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G009082P05AtanMagnitude : Rat := ((13413510514117000493 : Rat) / 96294619509375000000)
def q11EdgeS005G009082P05AtanReduced : Rat := ((13413510514117000493 : Rat) / 96294619509375000000)
def q11EdgeS005G009082P05AtanRatio : Rat := ((-42640577452906998028 : Rat) / 398591988551617000493)
def q11EdgeS005G009082P05AtanDown : Rat := ((-14702945641 : Rat) / 137438953472)
def q11EdgeS005G009082P05AtanUp : Rat := ((-117623565127 : Rat) / 1099511627776)
def q11EdgeS005G009082P05AtanIndex : Nat := 1
theorem q11EdgeS005G009082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G009082P05AtanArgument = q11EdgeS005G009082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS005G009082P05AtanArgument = N3.frac (13413510514117000493) (96294619509375000000) := by simp only [q11EdgeS005G009082P05AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (96294619509375000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 96294619509375000000 ≤ (13413510514117000493 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G009082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G009082P05AtanMagnitude = N3.frac (13413510514117000493) (96294619509375000000) := by simp only [q11EdgeS005G009082P05AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (96294619509375000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (96294619509375000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (13413510514117000493 : Int) * 96294619509375000000 = (13413510514117000493 : Int) * 96294619509375000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G009082P05AtanArgument = q11EdgeS005G009082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G009082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS005G009082P05AtanMagnitude = q11EdgeS005G009082P05AtanReduced := by
  have hBridge1 : q11EdgeS005G009082P05AtanMagnitude = N3.frac (13413510514117000493) (96294619509375000000) := by simp only [q11EdgeS005G009082P05AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (96294619509375000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (13413510514117000493 : Int) * 1 ≤ (1 : Int) * 96294619509375000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G009082P05AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G009082P05AtanReduced = N3.frac (13413510514117000493) (96294619509375000000) := by simp only [q11EdgeS005G009082P05AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (96294619509375000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (96294619509375000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (13413510514117000493 : Int) * 96294619509375000000 = (13413510514117000493 : Int) * 96294619509375000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G009082P05AtanMagnitude = q11EdgeS005G009082P05AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G009082P05AtanIndex_exact : atIdx q11EdgeS005G009082P05AtanReduced = q11EdgeS005G009082P05AtanIndex := by
  have hBridge1 : q11EdgeS005G009082P05AtanReduced = N3.frac (13413510514117000493) (96294619509375000000) := by simp only [q11EdgeS005G009082P05AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (96294619509375000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 96294619509375000000 ≤ (13413510514117000493 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G009082P05AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (96294619509375000000 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (13413510514117000493 : Int) * 8 < (3 : Int) * 96294619509375000000 := by decide +kernel
  have hBridge25 : q11EdgeS005G009082P05AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G009082P05AtanIndex]
theorem q11EdgeS005G009082P05AtanRatio_exact : (q11EdgeS005G009082P05AtanReduced - (q11EdgeS005G009082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS005G009082P05AtanReduced * ((q11EdgeS005G009082P05AtanIndex : Rat) / 4)) = q11EdgeS005G009082P05AtanRatio := by
  have hBridge1 : q11EdgeS005G009082P05AtanReduced = N3.frac (13413510514117000493) (96294619509375000000) := by simp only [q11EdgeS005G009082P05AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G009082P05AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G009082P05AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G009082P05AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G009082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (96294619509375000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (96294619509375000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((13413510514117000493 : Int) * 4 - (1 : Int) * 96294619509375000000) * (96294619509375000000 : Int) = (-10660144363226749507 : Int) * 96294619509375000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G009082P05AtanReduced - ((q11EdgeS005G009082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (-10660144363226749507) (96294619509375000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (96294619509375000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (385178478037500000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (13413510514117000493 : Int) * (1 : Int) * (385178478037500000000 : Int) = (13413510514117000493 : Int) * 96294619509375000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G009082P05AtanReduced * ((q11EdgeS005G009082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (13413510514117000493) (385178478037500000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (385178478037500000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (385178478037500000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 385178478037500000000 + (13413510514117000493 : Int) * 1) * (385178478037500000000 : Int) = (398591988551617000493 : Int) * 1 * 385178478037500000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G009082P05AtanReduced * ((q11EdgeS005G009082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (398591988551617000493) (385178478037500000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (96294619509375000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (385178478037500000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (398591988551617000493 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (398591988551617000493 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-10660144363226749507 : Int) * 385178478037500000000 * (398591988551617000493 : Int) = (-42640577452906998028 : Int) * 96294619509375000000 * (398591988551617000493 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G009082P05AtanReduced - ((q11EdgeS005G009082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G009082P05AtanReduced * ((q11EdgeS005G009082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-42640577452906998028) (398591988551617000493) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G009082P05AtanRatio = N3.frac (-42640577452906998028) (398591988551617000493) := by simp only [q11EdgeS005G009082P05AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (398591988551617000493 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (398591988551617000493 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-42640577452906998028 : Int) * 398591988551617000493 = (-42640577452906998028 : Int) * 398591988551617000493 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G009082P05AtanReduced - ((q11EdgeS005G009082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G009082P05AtanReduced * ((q11EdgeS005G009082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G009082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G009082P05AtanDown_exact : rdn q11EdgeS005G009082P05AtanRatio = q11EdgeS005G009082P05AtanDown := by
  have hBridge1 : q11EdgeS005G009082P05AtanRatio = N3.frac (-42640577452906998028) (398591988551617000493) := by simp only [q11EdgeS005G009082P05AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (398591988551617000493 : Nat) := by decide +kernel
  have hInt3 : (-117623565128 : Int) * 398591988551617000493 ≤ (-42640577452906998028 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-42640577452906998028 : Int) * 1099511627776 < ((-117623565128 : Int)+1) * 398591988551617000493 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G009082P05AtanRatio) = N3.frac (-117623565128) 1099511627776 := root129_rdn_cert (-117623565128 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G009082P05AtanDown = N3.frac (-14702945641) (137438953472) := by simp only [q11EdgeS005G009082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-117623565128 : Int) * 137438953472 = (-14702945641 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G009082P05AtanRatio) = q11EdgeS005G009082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G009082P05AtanUp_exact : rup q11EdgeS005G009082P05AtanRatio = q11EdgeS005G009082P05AtanUp := by
  have hBridge1 : q11EdgeS005G009082P05AtanRatio = N3.frac (-42640577452906998028) (398591988551617000493) := by simp only [q11EdgeS005G009082P05AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (398591988551617000493 : Nat) := by decide +kernel
  have hInt3 : ((-117623565127 : Int)-1) * 398591988551617000493 < (-42640577452906998028 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-42640577452906998028 : Int) * 1099511627776 ≤ (-117623565127 : Int) * 398591988551617000493 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G009082P05AtanRatio) = N3.frac (-117623565127) 1099511627776 := root129_rup_cert (-117623565127 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G009082P05AtanUp = N3.frac (-117623565127) (1099511627776) := by simp only [q11EdgeS005G009082P05AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-117623565127 : Int) * 1099511627776 = (-117623565127 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G009082P05AtanRatio) = q11EdgeS005G009082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G009082P05AtanH0 : Rat := ((8301432905993019089252027160667066712241505802212223021189417011657265564887306323688290907571010411179231105870677 : Rat) / (3465 * 2 ^ 370))
def q11EdgeS005G009082P05AtanH1 : Rat := ((146046995674134883992840702357287930856605868197735124334478610443451461841072273228185947643 : Rat) / (3465 * 2 ^ 296))
def q11EdgeS005G009082P05AtanH2 : Rat := ((4632965911952691767578654359884584967539077482947634136509318852234677 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS005G009082P05AtanH3 : Rat := ((35012898055657124340891631055985965593050094879 : Rat) / (693 * 2 ^ 148))
def q11EdgeS005G009082P05AtanH4 : Rat := ((205838535751564581294695 : Rat) / (99 * 2 ^ 74))
def q11EdgeS005G009082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G009082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G009082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G009082P05AtanP1 : Rat := ((216176610522200900881 : Rat) / (1 * 2 ^ 74))
def q11EdgeS005G009082P05AtanP2 : Rat := ((46732326936867341255494967700927986576161 : Rat) / (1 * 2 ^ 148))
def q11EdgeS005G009082P05AtanP3 : Rat := ((10102436039027329079023594805252835717146583763986748918497841 : Rat) / (1 * 2 ^ 222))
def q11EdgeS005G009082P05AtanP4 : Rat := ((2183910380934256898330495355058537465377809913653535206407437729084935015453497921 : Rat) / (1 * 2 ^ 296))
def q11EdgeS005G009082P05AtanP5 : Rat := ((472110343834616257517437984219774480109921541268596639373459073956093919378096674038986081108860568401 : Rat) / (1 * 2 ^ 370))
def q11EdgeS005G009082P05AtanP6 : Rat := ((102059213922638190066682033062399146001290161565474765713836091256997076153826496585111285293566855110468024860419921661281 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS005G009082P05AtanH6_exact : hsum (-q11EdgeS005G009082P05AtanDown ^ 2) 6 0 = q11EdgeS005G009082P05AtanH6 := by
  have hBridge1 : q11EdgeS005G009082P05AtanDown = N3.frac (-14702945641) (137438953472) := by simp only [q11EdgeS005G009082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-14702945641 : Int) * (-14702945641 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (216176610522200900881 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G009082P05AtanDown * q11EdgeS005G009082P05AtanDown) = N3.frac (216176610522200900881) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082P05AtanDown ^ 2) = (q11EdgeS005G009082P05AtanDown * q11EdgeS005G009082P05AtanDown) := pow_two q11EdgeS005G009082P05AtanDown
  have hBridge8 : (q11EdgeS005G009082P05AtanDown ^ 2) = N3.frac (216176610522200900881) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G009082P05AtanDown ^ 2)) = N3.frac (-216176610522200900881) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (216176610522200900881) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G009082P05AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G009082P05AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G009082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G009082P05AtanH5_exact : hsum (-q11EdgeS005G009082P05AtanDown ^ 2) 5 1 = q11EdgeS005G009082P05AtanH5 := by
  have hBridge1 : q11EdgeS005G009082P05AtanDown = N3.frac (-14702945641) (137438953472) := by simp only [q11EdgeS005G009082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-14702945641 : Int) * (-14702945641 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (216176610522200900881 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G009082P05AtanDown * q11EdgeS005G009082P05AtanDown) = N3.frac (216176610522200900881) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082P05AtanDown ^ 2) = (q11EdgeS005G009082P05AtanDown * q11EdgeS005G009082P05AtanDown) := pow_two q11EdgeS005G009082P05AtanDown
  have hBridge8 : (q11EdgeS005G009082P05AtanDown ^ 2) = N3.frac (216176610522200900881) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G009082P05AtanDown ^ 2)) = N3.frac (-216176610522200900881) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (216176610522200900881) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G009082P05AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G009082P05AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G009082P05AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G009082P05AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-216176610522200900881 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G009082P05AtanDown ^ 2)) * q11EdgeS005G009082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G009082P05AtanDown ^ 2)) * q11EdgeS005G009082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G009082P05AtanDown ^ 2)) * q11EdgeS005G009082P05AtanH6)) = q11EdgeS005G009082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G009082P05AtanDown ^ 2) 5 0 q11EdgeS005G009082P05AtanH6 q11EdgeS005G009082P05AtanH5 q11EdgeS005G009082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ad8dca65932c005b : q11EdgeS005G009082P05AtanH4 = N3.frac (205838535751564581294695) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS005G009082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082P05AtanH4_exact : hsum (-q11EdgeS005G009082P05AtanDown ^ 2) 4 2 = q11EdgeS005G009082P05AtanH4 := by
  have hBridge1 : q11EdgeS005G009082P05AtanDown = N3.frac (-14702945641) (137438953472) := by simp only [q11EdgeS005G009082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-14702945641 : Int) * (-14702945641 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (216176610522200900881 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G009082P05AtanDown * q11EdgeS005G009082P05AtanDown) = N3.frac (216176610522200900881) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082P05AtanDown ^ 2) = (q11EdgeS005G009082P05AtanDown * q11EdgeS005G009082P05AtanDown) := pow_two q11EdgeS005G009082P05AtanDown
  have hBridge8 : (q11EdgeS005G009082P05AtanDown ^ 2) = N3.frac (216176610522200900881) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G009082P05AtanDown ^ 2)) = N3.frac (-216176610522200900881) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (216176610522200900881) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G009082P05AtanH4 = N3.frac (205838535751564581294695) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_ad8dca65932c005b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G009082P05AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G009082P05AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-216176610522200900881 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-216176610522200900881 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G009082P05AtanDown ^ 2)) * q11EdgeS005G009082P05AtanH5) = N3.frac (-216176610522200900881) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-216176610522200900881 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (205838535751564581294695 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G009082P05AtanDown ^ 2)) * q11EdgeS005G009082P05AtanH5)) = N3.frac (205838535751564581294695) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (205838535751564581294695 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (205838535751564581294695 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G009082P05AtanDown ^ 2)) * q11EdgeS005G009082P05AtanH5)) = q11EdgeS005G009082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G009082P05AtanDown ^ 2) 4 1 q11EdgeS005G009082P05AtanH5 q11EdgeS005G009082P05AtanH4 q11EdgeS005G009082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_7d5731e2b43c0020 : q11EdgeS005G009082P05AtanH3 = N3.frac (35012898055657124340891631055985965593050094879) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS005G009082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082P05AtanH3_exact : hsum (-q11EdgeS005G009082P05AtanDown ^ 2) 3 3 = q11EdgeS005G009082P05AtanH3 := by
  have hBridge1 : q11EdgeS005G009082P05AtanDown = N3.frac (-14702945641) (137438953472) := by simp only [q11EdgeS005G009082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-14702945641 : Int) * (-14702945641 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (216176610522200900881 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G009082P05AtanDown * q11EdgeS005G009082P05AtanDown) = N3.frac (216176610522200900881) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082P05AtanDown ^ 2) = (q11EdgeS005G009082P05AtanDown * q11EdgeS005G009082P05AtanDown) := pow_two q11EdgeS005G009082P05AtanDown
  have hBridge8 : (q11EdgeS005G009082P05AtanDown ^ 2) = N3.frac (216176610522200900881) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G009082P05AtanDown ^ 2)) = N3.frac (-216176610522200900881) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (216176610522200900881) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G009082P05AtanH3 = N3.frac (35012898055657124340891631055985965593050094879) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_7d5731e2b43c0020
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G009082P05AtanH4 = N3.frac (205838535751564581294695) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_ad8dca65932c005b
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-216176610522200900881 : Int) * (205838535751564581294695 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-44497476973626102185849526841291290346126295 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G009082P05AtanDown ^ 2)) * q11EdgeS005G009082P05AtanH4) = N3.frac (-44497476973626102185849526841291290346126295) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-44497476973626102185849526841291290346126295 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35012898055657124340891631055985965593050094879 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G009082P05AtanDown ^ 2)) * q11EdgeS005G009082P05AtanH4)) = N3.frac (35012898055657124340891631055985965593050094879) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35012898055657124340891631055985965593050094879 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35012898055657124340891631055985965593050094879 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G009082P05AtanDown ^ 2)) * q11EdgeS005G009082P05AtanH4)) = q11EdgeS005G009082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G009082P05AtanDown ^ 2) 3 2 q11EdgeS005G009082P05AtanH4 q11EdgeS005G009082P05AtanH3 q11EdgeS005G009082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_8033141a0549bf43 : q11EdgeS005G009082P05AtanH2 = N3.frac (4632965911952691767578654359884584967539077482947634136509318852234677) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS005G009082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082P05AtanH2_exact : hsum (-q11EdgeS005G009082P05AtanDown ^ 2) 2 4 = q11EdgeS005G009082P05AtanH2 := by
  have hBridge1 : q11EdgeS005G009082P05AtanDown = N3.frac (-14702945641) (137438953472) := by simp only [q11EdgeS005G009082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-14702945641 : Int) * (-14702945641 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (216176610522200900881 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G009082P05AtanDown * q11EdgeS005G009082P05AtanDown) = N3.frac (216176610522200900881) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082P05AtanDown ^ 2) = (q11EdgeS005G009082P05AtanDown * q11EdgeS005G009082P05AtanDown) := pow_two q11EdgeS005G009082P05AtanDown
  have hBridge8 : (q11EdgeS005G009082P05AtanDown ^ 2) = N3.frac (216176610522200900881) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G009082P05AtanDown ^ 2)) = N3.frac (-216176610522200900881) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (216176610522200900881) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G009082P05AtanH2 = N3.frac (4632965911952691767578654359884584967539077482947634136509318852234677) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_8033141a0549bf43
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G009082P05AtanH3 = N3.frac (35012898055657124340891631055985965593050094879) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_7d5731e2b43c0020
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-216176610522200900881 : Int) * (35012898055657124340891631055985965593050094879 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-7568969626231315369481200788313209333711557651504009168376324688399 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G009082P05AtanDown ^ 2)) * q11EdgeS005G009082P05AtanH3) = N3.frac (-7568969626231315369481200788313209333711557651504009168376324688399) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-7568969626231315369481200788313209333711557651504009168376324688399 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4632965911952691767578654359884584967539077482947634136509318852234677 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G009082P05AtanDown ^ 2)) * q11EdgeS005G009082P05AtanH3)) = N3.frac (4632965911952691767578654359884584967539077482947634136509318852234677) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4632965911952691767578654359884584967539077482947634136509318852234677 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4632965911952691767578654359884584967539077482947634136509318852234677 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G009082P05AtanDown ^ 2)) * q11EdgeS005G009082P05AtanH3)) = q11EdgeS005G009082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G009082P05AtanDown ^ 2) 2 3 q11EdgeS005G009082P05AtanH3 q11EdgeS005G009082P05AtanH2 q11EdgeS005G009082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_4f44bc3e35479cc3 : q11EdgeS005G009082P05AtanH1 = N3.frac (146046995674134883992840702357287930856605868197735124334478610443451461841072273228185947643) (((3465 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS005G009082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082P05AtanH1_exact : hsum (-q11EdgeS005G009082P05AtanDown ^ 2) 1 5 = q11EdgeS005G009082P05AtanH1 := by
  have hBridge1 : q11EdgeS005G009082P05AtanDown = N3.frac (-14702945641) (137438953472) := by simp only [q11EdgeS005G009082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-14702945641 : Int) * (-14702945641 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (216176610522200900881 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G009082P05AtanDown * q11EdgeS005G009082P05AtanDown) = N3.frac (216176610522200900881) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082P05AtanDown ^ 2) = (q11EdgeS005G009082P05AtanDown * q11EdgeS005G009082P05AtanDown) := pow_two q11EdgeS005G009082P05AtanDown
  have hBridge8 : (q11EdgeS005G009082P05AtanDown ^ 2) = N3.frac (216176610522200900881) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G009082P05AtanDown ^ 2)) = N3.frac (-216176610522200900881) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (216176610522200900881) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G009082P05AtanH1 = N3.frac (146046995674134883992840702357287930856605868197735124334478610443451461841072273228185947643) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_4f44bc3e35479cc3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G009082P05AtanH2 = N3.frac (4632965911952691767578654359884584967539077482947634136509318852234677) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_8033141a0549bf43
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-216176610522200900881 : Int) * (4632965911952691767578654359884584967539077482947634136509318852234677 : Int) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (-1001538867510830359662720774764055144297006470024648758317778244317938235593595249428050437 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G009082P05AtanDown ^ 2)) * q11EdgeS005G009082P05AtanH2) = N3.frac (-1001538867510830359662720774764055144297006470024648758317778244317938235593595249428050437) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) + (-1001538867510830359662720774764055144297006470024648758317778244317938235593595249428050437 : Int) * 3) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (146046995674134883992840702357287930856605868197735124334478610443451461841072273228185947643 : Int) * 3 * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G009082P05AtanDown ^ 2)) * q11EdgeS005G009082P05AtanH2)) = N3.frac (146046995674134883992840702357287930856605868197735124334478610443451461841072273228185947643) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (146046995674134883992840702357287930856605868197735124334478610443451461841072273228185947643 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) = (146046995674134883992840702357287930856605868197735124334478610443451461841072273228185947643 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G009082P05AtanDown ^ 2)) * q11EdgeS005G009082P05AtanH2)) = q11EdgeS005G009082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G009082P05AtanDown ^ 2) 1 4 q11EdgeS005G009082P05AtanH2 q11EdgeS005G009082P05AtanH1 q11EdgeS005G009082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_8c416c09edb9ca2f : q11EdgeS005G009082P05AtanH0 = N3.frac (8301432905993019089252027160667066712241505802212223021189417011657265564887306323688290907571010411179231105870677) (((3465 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS005G009082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082P05AtanH0_exact : hsum (-q11EdgeS005G009082P05AtanDown ^ 2) 0 6 = q11EdgeS005G009082P05AtanH0 := by
  have hBridge1 : q11EdgeS005G009082P05AtanDown = N3.frac (-14702945641) (137438953472) := by simp only [q11EdgeS005G009082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-14702945641 : Int) * (-14702945641 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (216176610522200900881 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G009082P05AtanDown * q11EdgeS005G009082P05AtanDown) = N3.frac (216176610522200900881) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082P05AtanDown ^ 2) = (q11EdgeS005G009082P05AtanDown * q11EdgeS005G009082P05AtanDown) := pow_two q11EdgeS005G009082P05AtanDown
  have hBridge8 : (q11EdgeS005G009082P05AtanDown ^ 2) = N3.frac (216176610522200900881) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G009082P05AtanDown ^ 2)) = N3.frac (-216176610522200900881) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (216176610522200900881) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G009082P05AtanH0 = N3.frac (8301432905993019089252027160667066712241505802212223021189417011657265564887306323688290907571010411179231105870677) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_8c416c09edb9ca2f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G009082P05AtanH1 = N3.frac (146046995674134883992840702357287930856605868197735124334478610443451461841072273228185947643) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_4f44bc3e35479cc3
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-216176610522200900881 : Int) * (146046995674134883992840702357287930856605868197735124334478610443451461841072273228185947643 : Int) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (-31571944501785016616312313636987354811795990522321211259364521894457209663342771071867330537890510170559298573483 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G009082P05AtanDown ^ 2)) * q11EdgeS005G009082P05AtanH1) = N3.frac (-31571944501785016616312313636987354811795990522321211259364521894457209663342771071867330537890510170559298573483) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) + (-31571944501785016616312313636987354811795990522321211259364521894457209663342771071867330537890510170559298573483 : Int) * 1) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (8301432905993019089252027160667066712241505802212223021189417011657265564887306323688290907571010411179231105870677 : Int) * 1 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G009082P05AtanDown ^ 2)) * q11EdgeS005G009082P05AtanH1)) = N3.frac (8301432905993019089252027160667066712241505802212223021189417011657265564887306323688290907571010411179231105870677) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8301432905993019089252027160667066712241505802212223021189417011657265564887306323688290907571010411179231105870677 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) = (8301432905993019089252027160667066712241505802212223021189417011657265564887306323688290907571010411179231105870677 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G009082P05AtanDown ^ 2)) * q11EdgeS005G009082P05AtanH1)) = q11EdgeS005G009082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G009082P05AtanDown ^ 2) 0 5 q11EdgeS005G009082P05AtanH1 q11EdgeS005G009082P05AtanH0 q11EdgeS005G009082P05AtanH1_exact hBridge33
theorem q11EdgeS005G009082P05AtanP0_exact : (q11EdgeS005G009082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G009082P05AtanP0 := by
  have hBridge1 : q11EdgeS005G009082P05AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G009082P05AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G009082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_2bf6631e20ddd0a9 : q11EdgeS005G009082P05AtanP1 = N3.frac (216176610522200900881) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS005G009082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082P05AtanP1_exact : (q11EdgeS005G009082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G009082P05AtanP1 := by
  have hBridge1 : q11EdgeS005G009082P05AtanP1 = N3.frac (216176610522200900881) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_2bf6631e20ddd0a9
  have hBridge2 : q11EdgeS005G009082P05AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G009082P05AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G009082P05AtanDown = N3.frac (-14702945641) (137438953472) := by simp only [q11EdgeS005G009082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-14702945641 : Int) * (-14702945641 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (216176610522200900881 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G009082P05AtanDown * q11EdgeS005G009082P05AtanDown) = N3.frac (216176610522200900881) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082P05AtanDown ^ 2) = (q11EdgeS005G009082P05AtanDown * q11EdgeS005G009082P05AtanDown) := pow_two q11EdgeS005G009082P05AtanDown
  have hBridge10 : (q11EdgeS005G009082P05AtanDown ^ 2) = N3.frac (216176610522200900881) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (216176610522200900881 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (216176610522200900881 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G009082P05AtanP0 * (q11EdgeS005G009082P05AtanDown ^ 2)) = N3.frac (216176610522200900881) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (216176610522200900881 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (216176610522200900881 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G009082P05AtanP0 * (q11EdgeS005G009082P05AtanDown ^ 2)) = q11EdgeS005G009082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082P05AtanDown ^ 2) 0 q11EdgeS005G009082P05AtanP0 q11EdgeS005G009082P05AtanP1 q11EdgeS005G009082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a3b9fd9e18a2f7bd : q11EdgeS005G009082P05AtanP2 = N3.frac (46732326936867341255494967700927986576161) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS005G009082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082P05AtanP2_exact : (q11EdgeS005G009082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G009082P05AtanP2 := by
  have hBridge1 : q11EdgeS005G009082P05AtanP2 = N3.frac (46732326936867341255494967700927986576161) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_a3b9fd9e18a2f7bd
  have hBridge2 : q11EdgeS005G009082P05AtanP1 = N3.frac (216176610522200900881) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_2bf6631e20ddd0a9
  have hBridge3 : q11EdgeS005G009082P05AtanDown = N3.frac (-14702945641) (137438953472) := by simp only [q11EdgeS005G009082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-14702945641 : Int) * (-14702945641 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (216176610522200900881 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G009082P05AtanDown * q11EdgeS005G009082P05AtanDown) = N3.frac (216176610522200900881) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082P05AtanDown ^ 2) = (q11EdgeS005G009082P05AtanDown * q11EdgeS005G009082P05AtanDown) := pow_two q11EdgeS005G009082P05AtanDown
  have hBridge10 : (q11EdgeS005G009082P05AtanDown ^ 2) = N3.frac (216176610522200900881) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (216176610522200900881 : Int) * (216176610522200900881 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (46732326936867341255494967700927986576161 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G009082P05AtanP1 * (q11EdgeS005G009082P05AtanDown ^ 2)) = N3.frac (46732326936867341255494967700927986576161) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (46732326936867341255494967700927986576161 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (46732326936867341255494967700927986576161 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G009082P05AtanP1 * (q11EdgeS005G009082P05AtanDown ^ 2)) = q11EdgeS005G009082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082P05AtanDown ^ 2) 1 q11EdgeS005G009082P05AtanP1 q11EdgeS005G009082P05AtanP2 q11EdgeS005G009082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_21b45aeb13966cbe : q11EdgeS005G009082P05AtanP3 = N3.frac (10102436039027329079023594805252835717146583763986748918497841) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS005G009082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082P05AtanP3_exact : (q11EdgeS005G009082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G009082P05AtanP3 := by
  have hBridge1 : q11EdgeS005G009082P05AtanP3 = N3.frac (10102436039027329079023594805252835717146583763986748918497841) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_21b45aeb13966cbe
  have hBridge2 : q11EdgeS005G009082P05AtanP2 = N3.frac (46732326936867341255494967700927986576161) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_a3b9fd9e18a2f7bd
  have hBridge3 : q11EdgeS005G009082P05AtanDown = N3.frac (-14702945641) (137438953472) := by simp only [q11EdgeS005G009082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-14702945641 : Int) * (-14702945641 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (216176610522200900881 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G009082P05AtanDown * q11EdgeS005G009082P05AtanDown) = N3.frac (216176610522200900881) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082P05AtanDown ^ 2) = (q11EdgeS005G009082P05AtanDown * q11EdgeS005G009082P05AtanDown) := pow_two q11EdgeS005G009082P05AtanDown
  have hBridge10 : (q11EdgeS005G009082P05AtanDown ^ 2) = N3.frac (216176610522200900881) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (46732326936867341255494967700927986576161 : Int) * (216176610522200900881 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (10102436039027329079023594805252835717146583763986748918497841 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G009082P05AtanP2 * (q11EdgeS005G009082P05AtanDown ^ 2)) = N3.frac (10102436039027329079023594805252835717146583763986748918497841) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10102436039027329079023594805252835717146583763986748918497841 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (10102436039027329079023594805252835717146583763986748918497841 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G009082P05AtanP2 * (q11EdgeS005G009082P05AtanDown ^ 2)) = q11EdgeS005G009082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082P05AtanDown ^ 2) 2 q11EdgeS005G009082P05AtanP2 q11EdgeS005G009082P05AtanP3 q11EdgeS005G009082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_1e5668394a85ccd3 : q11EdgeS005G009082P05AtanP4 = N3.frac (2183910380934256898330495355058537465377809913653535206407437729084935015453497921) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS005G009082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082P05AtanP4_exact : (q11EdgeS005G009082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G009082P05AtanP4 := by
  have hBridge1 : q11EdgeS005G009082P05AtanP4 = N3.frac (2183910380934256898330495355058537465377809913653535206407437729084935015453497921) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_1e5668394a85ccd3
  have hBridge2 : q11EdgeS005G009082P05AtanP3 = N3.frac (10102436039027329079023594805252835717146583763986748918497841) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_21b45aeb13966cbe
  have hBridge3 : q11EdgeS005G009082P05AtanDown = N3.frac (-14702945641) (137438953472) := by simp only [q11EdgeS005G009082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-14702945641 : Int) * (-14702945641 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (216176610522200900881 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G009082P05AtanDown * q11EdgeS005G009082P05AtanDown) = N3.frac (216176610522200900881) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082P05AtanDown ^ 2) = (q11EdgeS005G009082P05AtanDown * q11EdgeS005G009082P05AtanDown) := pow_two q11EdgeS005G009082P05AtanDown
  have hBridge10 : (q11EdgeS005G009082P05AtanDown ^ 2) = N3.frac (216176610522200900881) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10102436039027329079023594805252835717146583763986748918497841 : Int) * (216176610522200900881 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (2183910380934256898330495355058537465377809913653535206407437729084935015453497921 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G009082P05AtanP3 * (q11EdgeS005G009082P05AtanDown ^ 2)) = N3.frac (2183910380934256898330495355058537465377809913653535206407437729084935015453497921) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2183910380934256898330495355058537465377809913653535206407437729084935015453497921 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (2183910380934256898330495355058537465377809913653535206407437729084935015453497921 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G009082P05AtanP3 * (q11EdgeS005G009082P05AtanDown ^ 2)) = q11EdgeS005G009082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082P05AtanDown ^ 2) 3 q11EdgeS005G009082P05AtanP3 q11EdgeS005G009082P05AtanP4 q11EdgeS005G009082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_4b90708a062fdce6 : q11EdgeS005G009082P05AtanP5 = N3.frac (472110343834616257517437984219774480109921541268596639373459073956093919378096674038986081108860568401) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS005G009082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082P05AtanP5_exact : (q11EdgeS005G009082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G009082P05AtanP5 := by
  have hBridge1 : q11EdgeS005G009082P05AtanP5 = N3.frac (472110343834616257517437984219774480109921541268596639373459073956093919378096674038986081108860568401) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_4b90708a062fdce6
  have hBridge2 : q11EdgeS005G009082P05AtanP4 = N3.frac (2183910380934256898330495355058537465377809913653535206407437729084935015453497921) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_1e5668394a85ccd3
  have hBridge3 : q11EdgeS005G009082P05AtanDown = N3.frac (-14702945641) (137438953472) := by simp only [q11EdgeS005G009082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-14702945641 : Int) * (-14702945641 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (216176610522200900881 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G009082P05AtanDown * q11EdgeS005G009082P05AtanDown) = N3.frac (216176610522200900881) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082P05AtanDown ^ 2) = (q11EdgeS005G009082P05AtanDown * q11EdgeS005G009082P05AtanDown) := pow_two q11EdgeS005G009082P05AtanDown
  have hBridge10 : (q11EdgeS005G009082P05AtanDown ^ 2) = N3.frac (216176610522200900881) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2183910380934256898330495355058537465377809913653535206407437729084935015453497921 : Int) * (216176610522200900881 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (472110343834616257517437984219774480109921541268596639373459073956093919378096674038986081108860568401 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G009082P05AtanP4 * (q11EdgeS005G009082P05AtanDown ^ 2)) = N3.frac (472110343834616257517437984219774480109921541268596639373459073956093919378096674038986081108860568401) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (472110343834616257517437984219774480109921541268596639373459073956093919378096674038986081108860568401 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (472110343834616257517437984219774480109921541268596639373459073956093919378096674038986081108860568401 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G009082P05AtanP4 * (q11EdgeS005G009082P05AtanDown ^ 2)) = q11EdgeS005G009082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082P05AtanDown ^ 2) 4 q11EdgeS005G009082P05AtanP4 q11EdgeS005G009082P05AtanP5 q11EdgeS005G009082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a340e5fb6b6b857e : q11EdgeS005G009082P05AtanP6 = N3.frac (102059213922638190066682033062399146001290161565474765713836091256997076153826496585111285293566855110468024860419921661281) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS005G009082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082P05AtanP6_exact : (q11EdgeS005G009082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G009082P05AtanP6 := by
  have hBridge1 : q11EdgeS005G009082P05AtanP6 = N3.frac (102059213922638190066682033062399146001290161565474765713836091256997076153826496585111285293566855110468024860419921661281) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_a340e5fb6b6b857e
  have hBridge2 : q11EdgeS005G009082P05AtanP5 = N3.frac (472110343834616257517437984219774480109921541268596639373459073956093919378096674038986081108860568401) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_4b90708a062fdce6
  have hBridge3 : q11EdgeS005G009082P05AtanDown = N3.frac (-14702945641) (137438953472) := by simp only [q11EdgeS005G009082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-14702945641 : Int) * (-14702945641 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (216176610522200900881 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G009082P05AtanDown * q11EdgeS005G009082P05AtanDown) = N3.frac (216176610522200900881) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082P05AtanDown ^ 2) = (q11EdgeS005G009082P05AtanDown * q11EdgeS005G009082P05AtanDown) := pow_two q11EdgeS005G009082P05AtanDown
  have hBridge10 : (q11EdgeS005G009082P05AtanDown ^ 2) = N3.frac (216176610522200900881) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (472110343834616257517437984219774480109921541268596639373459073956093919378096674038986081108860568401 : Int) * (216176610522200900881 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (102059213922638190066682033062399146001290161565474765713836091256997076153826496585111285293566855110468024860419921661281 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G009082P05AtanP5 * (q11EdgeS005G009082P05AtanDown ^ 2)) = N3.frac (102059213922638190066682033062399146001290161565474765713836091256997076153826496585111285293566855110468024860419921661281) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (102059213922638190066682033062399146001290161565474765713836091256997076153826496585111285293566855110468024860419921661281 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (102059213922638190066682033062399146001290161565474765713836091256997076153826496585111285293566855110468024860419921661281 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G009082P05AtanP5 * (q11EdgeS005G009082P05AtanDown ^ 2)) = q11EdgeS005G009082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082P05AtanDown ^ 2) 5 q11EdgeS005G009082P05AtanP5 q11EdgeS005G009082P05AtanP6 q11EdgeS005G009082P05AtanP5_exact hBridge19
def q11EdgeS005G009082P05AtanSeries : QI := ⟨((-29972325832446076326331598198580267857773393497876400343944391253918044276938670913463219709811842869816567745503511396141809570408556669901230533009 : Rat) / (45045 * 2 ^ 481)), ((-29972325832179892600536352290787185368876935888699006184130627952302216311094522654671037342984345466440527478032556823037836076581726953062822614639 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS005G009082P05AtanShifted : QI := ⟨((3712183333497434666569008648144421311445913556616986690757102505923454302426792129105232733401904053866056261904630048270484163070842248341314984780365250424444223 : Rat) / (4295825958251953125 * 2 ^ 481)), ((3712183333522819924896275585551821248994245179507604716039346779582321420099326228662869170505942556827149880404475033895517647556114156352914500182958306459151041 : Rat) / (4295825958251953125 * 2 ^ 481))⟩
def q11EdgeS005G009082P05AtanPositive : QI := ⟨((3712183333497434666569008648144421311445913556616986690757102505923454302426792129105232733401904053866056261904630048270484163070842248341314984780365250424444223 : Rat) / (4295825958251953125 * 2 ^ 481)), ((3712183333522819924896275585551821248994245179507604716039346779582321420099326228662869170505942556827149880404475033895517647556114156352914500182958306459151041 : Rat) / (4295825958251953125 * 2 ^ 481))⟩
def q11EdgeS005G009082P05AtanValue : QI := ⟨((4755592927 : Rat) / 34359738368), ((76089486833 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_3a27e44c4aca8a69 : q11EdgeS005G009082P05AtanSeries.lo = N3.frac (-29972325832446076326331598198580267857773393497876400343944391253918044276938670913463219709811842869816567745503511396141809570408556669901230533009) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G009082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7df8b8ed533cea55 : q11EdgeS005G009082P05AtanSeries.hi = N3.frac (-29972325832179892600536352290787185368876935888699006184130627952302216311094522654671037342984345466440527478032556823037836076581726953062822614639) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G009082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082P05AtanSeries_exact : atser q11EdgeS005G009082P05AtanRatio = q11EdgeS005G009082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G009082P05AtanRatio q11EdgeS005G009082P05AtanDown q11EdgeS005G009082P05AtanUp q11EdgeS005G009082P05AtanH0 q11EdgeS005G009082P05AtanP6 q11EdgeS005G009082P05AtanSeries
    q11EdgeS005G009082P05AtanDown_exact q11EdgeS005G009082P05AtanUp_exact q11EdgeS005G009082P05AtanH0_exact q11EdgeS005G009082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G009082P05AtanDown = N3.frac (-14702945641) (137438953472) := by simp only [q11EdgeS005G009082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G009082P05AtanUp = N3.frac (-117623565127) (1099511627776) := by simp only [q11EdgeS005G009082P05AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G009082P05AtanH0 = N3.frac (8301432905993019089252027160667066712241505802212223021189417011657265564887306323688290907571010411179231105870677) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_8c416c09edb9ca2f
  have hBridge7 : q11EdgeS005G009082P05AtanP6 = N3.frac (102059213922638190066682033062399146001290161565474765713836091256997076153826496585111285293566855110468024860419921661281) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_a340e5fb6b6b857e
  have hInt8 : 0 < (137438953472 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-14702945641 : Int) * 1 < (0 : Int) * 137438953472 := by decide +kernel
  have hBridge11 : q11EdgeS005G009082P05AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-14702945641 : Int) * (8301432905993019089252027160667066712241505802212223021189417011657265564887306323688290907571010411179231105870677 : Int) * (((3465 * 2 ^ 407 : Nat) : Int) : Int) = (-122055516759224022794747882692343455169007449073912412626316789486877438923239223168104491842211121423013293657792879906868957 : Int) * 137438953472 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G009082P05AtanDown * q11EdgeS005G009082P05AtanH0) = N3.frac (-122055516759224022794747882692343455169007449073912412626316789486877438923239223168104491842211121423013293657792879906868957) (((3465 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G009082P05AtanDown) = N3.frac (14702945641) (137438953472) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-14702945641) (137438953472))
  have hInt18 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (14702945641 : Int) * (102059213922638190066682033062399146001290161565474765713836091256997076153826496585111285293566855110468024860419921661281 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (1500571074467739687861052097347819404701791761365282942647742611335543371585648333436363357606956197688534419591390720619292957426121 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G009082P05AtanDown) * q11EdgeS005G009082P05AtanP6) = N3.frac (1500571074467739687861052097347819404701791761365282942647742611335543371585648333436363357606956197688534419591390720619292957426121) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1500571074467739687861052097347819404701791761365282942647742611335543371585648333436363357606956197688534419591390720619292957426121 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (1500571074467739687861052097347819404701791761365282942647742611335543371585648333436363357606956197688534419591390720619292957426121 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G009082P05AtanDown) * q11EdgeS005G009082P05AtanP6) / (13 : Rat)) = N3.frac (1500571074467739687861052097347819404701791761365282942647742611335543371585648333436363357606956197688534419591390720619292957426121) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-122055516759224022794747882692343455169007449073912412626316789486877438923239223168104491842211121423013293657792879906868957 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (1500571074467739687861052097347819404701791761365282942647742611335543371585648333436363357606956197688534419591390720619292957426121 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (-29972325832446076326331598198580267857773393497876400343944391253918044276938670913463219709811842869816567745503511396141809570408556669901230533009 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G009082P05AtanDown * q11EdgeS005G009082P05AtanH0) - (((-q11EdgeS005G009082P05AtanDown) * q11EdgeS005G009082P05AtanP6) / (13 : Rat))) = N3.frac (-29972325832446076326331598198580267857773393497876400343944391253918044276938670913463219709811842869816567745503511396141809570408556669901230533009) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-122055516759224022794747882692343455169007449073912412626316789486877438923239223168104491842211121423013293657792879906868957 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (1500571074467739687861052097347819404701791761365282942647742611335543371585648333436363357606956197688534419591390720619292957426121 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (-29972325832435677368785536762543390766738773109401816927038129843125495420642115597898131166861128871748351539053529852614041232714664969706267514479 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G009082P05AtanDown * q11EdgeS005G009082P05AtanH0) + (((-q11EdgeS005G009082P05AtanDown) * q11EdgeS005G009082P05AtanP6) / (13 : Rat))) = N3.frac (-29972325832435677368785536762543390766738773109401816927038129843125495420642115597898131166861128871748351539053529852614041232714664969706267514479) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-117623565127 : Int) * 137438953472 - (-14702945641 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := by decide +kernel
  have hBridge44 : (q11EdgeS005G009082P05AtanUp - q11EdgeS005G009082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-29972325832435677368785536762543390766738773109401816927038129843125495420642115597898131166861128871748351539053529852614041232714664969706267514479 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 481 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (-29972325832179892600536352290787185368876935888699006184130627952302216311094522654671037342984345466440527478032556823037836076581726953062822614639 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G009082P05AtanDown * q11EdgeS005G009082P05AtanH0) + (((-q11EdgeS005G009082P05AtanDown) * q11EdgeS005G009082P05AtanP6) / (13 : Rat))) + (q11EdgeS005G009082P05AtanUp - q11EdgeS005G009082P05AtanDown)) = N3.frac (-29972325832179892600536352290787185368876935888699006184130627952302216311094522654671037342984345466440527478032556823037836076581726953062822614639) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G009082P05AtanSeries.lo = N3.frac (-29972325832446076326331598198580267857773393497876400343944391253918044276938670913463219709811842869816567745503511396141809570408556669901230533009) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_3a27e44c4aca8a69
  have hBridge53 : q11EdgeS005G009082P05AtanSeries.hi = N3.frac (-29972325832179892600536352290787185368876935888699006184130627952302216311094522654671037342984345466440527478032556823037836076581726953062822614639) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_7df8b8ed533cea55
  have hInt54 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-29972325832446076326331598198580267857773393497876400343944391253918044276938670913463219709811842869816567745503511396141809570408556669901230533009 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (-29972325832446076326331598198580267857773393497876400343944391253918044276938670913463219709811842869816567745503511396141809570408556669901230533009 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G009082P05AtanDown * q11EdgeS005G009082P05AtanH0) - (((-q11EdgeS005G009082P05AtanDown) * q11EdgeS005G009082P05AtanP6) / (13 : Rat))) = q11EdgeS005G009082P05AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-29972325832179892600536352290787185368876935888699006184130627952302216311094522654671037342984345466440527478032556823037836076581726953062822614639 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (-29972325832179892600536352290787185368876935888699006184130627952302216311094522654671037342984345466440527478032556823037836076581726953062822614639 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G009082P05AtanDown * q11EdgeS005G009082P05AtanH0) + (((-q11EdgeS005G009082P05AtanDown) * q11EdgeS005G009082P05AtanP6) / (13 : Rat))) + (q11EdgeS005G009082P05AtanUp - q11EdgeS005G009082P05AtanDown)) = q11EdgeS005G009082P05AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_e2ebc2adb8cd4052 : q11EdgeS005G009082P05AtanShifted.lo = N3.frac (3712183333497434666569008648144421311445913556616986690757102505923454302426792129105232733401904053866056261904630048270484163070842248341314984780365250424444223) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G009082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a3eb18688f862fa6 : q11EdgeS005G009082P05AtanShifted.hi = N3.frac (3712183333522819924896275585551821248994245179507604716039346779582321420099326228662869170505942556827149880404475033895517647556114156352914500182958306459151041) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G009082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082P05AtanShifted_exact : atanS q11EdgeS005G009082P05AtanReduced = q11EdgeS005G009082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G009082P05AtanReduced q11EdgeS005G009082P05AtanRatio q11EdgeS005G009082P05AtanIndex q11EdgeS005G009082P05AtanSeries q11EdgeS005G009082P05AtanShifted
    q11EdgeS005G009082P05AtanIndex_exact q11EdgeS005G009082P05AtanRatio_exact q11EdgeS005G009082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G009082P05AtanSeries.lo = N3.frac (-29972325832446076326331598198580267857773393497876400343944391253918044276938670913463219709811842869816567745503511396141809570408556669901230533009) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_3a27e44c4aca8a69
  have hBridge9 : q11EdgeS005G009082P05AtanSeries.hi = N3.frac (-29972325832179892600536352290787185368876935888699006184130627952302216311094522654671037342984345466440527478032556823037836076581726953062822614639) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_7df8b8ed533cea55
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (-29972325832446076326331598198580267857773393497876400343944391253918044276938670913463219709811842869816567745503511396141809570408556669901230533009 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (3712183333497434666569008648144421311445913556616986690757102505923454302426792129105232733401904053866056261904630048270484163070842248341314984780365250424444223 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G009082P05AtanSeries.lo) = N3.frac (3712183333497434666569008648144421311445913556616986690757102505923454302426792129105232733401904053866056261904630048270484163070842248341314984780365250424444223) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (-29972325832179892600536352290787185368876935888699006184130627952302216311094522654671037342984345466440527478032556823037836076581726953062822614639 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (3712183333522819924896275585551821248994245179507604716039346779582321420099326228662869170505942556827149880404475033895517647556114156352914500182958306459151041 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G009082P05AtanSeries.hi) = N3.frac (3712183333522819924896275585551821248994245179507604716039346779582321420099326228662869170505942556827149880404475033895517647556114156352914500182958306459151041) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G009082P05AtanShifted.lo = N3.frac (3712183333497434666569008648144421311445913556616986690757102505923454302426792129105232733401904053866056261904630048270484163070842248341314984780365250424444223) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_e2ebc2adb8cd4052
  have hBridge21 : q11EdgeS005G009082P05AtanShifted.hi = N3.frac (3712183333522819924896275585551821248994245179507604716039346779582321420099326228662869170505942556827149880404475033895517647556114156352914500182958306459151041) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a3eb18688f862fa6
  have hInt22 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (3712183333497434666569008648144421311445913556616986690757102505923454302426792129105232733401904053866056261904630048270484163070842248341314984780365250424444223 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (3712183333497434666569008648144421311445913556616986690757102505923454302426792129105232733401904053866056261904630048270484163070842248341314984780365250424444223 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G009082P05AtanSeries.lo) = q11EdgeS005G009082P05AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (3712183333522819924896275585551821248994245179507604716039346779582321420099326228662869170505942556827149880404475033895517647556114156352914500182958306459151041 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (3712183333522819924896275585551821248994245179507604716039346779582321420099326228662869170505942556827149880404475033895517647556114156352914500182958306459151041 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G009082P05AtanSeries.hi) = q11EdgeS005G009082P05AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G009082P05AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_8f442d8762d9fc0d : q11EdgeS005G009082P05AtanPositive.lo = N3.frac (3712183333497434666569008648144421311445913556616986690757102505923454302426792129105232733401904053866056261904630048270484163070842248341314984780365250424444223) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G009082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_45058bf6491bb9dc : q11EdgeS005G009082P05AtanPositive.hi = N3.frac (3712183333522819924896275585551821248994245179507604716039346779582321420099326228662869170505942556827149880404475033895517647556114156352914500182958306459151041) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G009082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082P05AtanPositive_exact : atanP q11EdgeS005G009082P05AtanMagnitude = q11EdgeS005G009082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G009082P05AtanMagnitude q11EdgeS005G009082P05AtanReduced q11EdgeS005G009082P05AtanShifted q11EdgeS005G009082P05AtanPositive
    q11EdgeS005G009082P05AtanReduced_exact q11EdgeS005G009082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G009082P05AtanMagnitude = N3.frac (13413510514117000493) (96294619509375000000) := by simp only [q11EdgeS005G009082P05AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (96294619509375000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (13413510514117000493 : Int) * 1 ≤ (1 : Int) * 96294619509375000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G009082P05AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G009082P05AtanShifted.lo = N3.frac (3712183333497434666569008648144421311445913556616986690757102505923454302426792129105232733401904053866056261904630048270484163070842248341314984780365250424444223) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_e2ebc2adb8cd4052
  have hBridge10 : q11EdgeS005G009082P05AtanShifted.hi = N3.frac (3712183333522819924896275585551821248994245179507604716039346779582321420099326228662869170505942556827149880404475033895517647556114156352914500182958306459151041) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a3eb18688f862fa6
  have hBridge11 : q11EdgeS005G009082P05AtanPositive.lo = N3.frac (3712183333497434666569008648144421311445913556616986690757102505923454302426792129105232733401904053866056261904630048270484163070842248341314984780365250424444223) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_8f442d8762d9fc0d
  have hBridge12 : q11EdgeS005G009082P05AtanPositive.hi = N3.frac (3712183333522819924896275585551821248994245179507604716039346779582321420099326228662869170505942556827149880404475033895517647556114156352914500182958306459151041) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_45058bf6491bb9dc
  have hInt13 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (3712183333497434666569008648144421311445913556616986690757102505923454302426792129105232733401904053866056261904630048270484163070842248341314984780365250424444223 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (3712183333497434666569008648144421311445913556616986690757102505923454302426792129105232733401904053866056261904630048270484163070842248341314984780365250424444223 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G009082P05AtanShifted.lo = q11EdgeS005G009082P05AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt19 : (3712183333522819924896275585551821248994245179507604716039346779582321420099326228662869170505942556827149880404475033895517647556114156352914500182958306459151041 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (3712183333522819924896275585551821248994245179507604716039346779582321420099326228662869170505942556827149880404475033895517647556114156352914500182958306459151041 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G009082P05AtanShifted.hi = q11EdgeS005G009082P05AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G009082P05AtanValue_exact : atanI q11EdgeS005G009082P05AtanArgument = q11EdgeS005G009082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G009082P05AtanArgument q11EdgeS005G009082P05AtanMagnitude q11EdgeS005G009082P05AtanPositive q11EdgeS005G009082P05AtanValue
    q11EdgeS005G009082P05AtanMagnitude_exact q11EdgeS005G009082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G009082P05AtanArgument = N3.frac (13413510514117000493) (96294619509375000000) := by simp only [q11EdgeS005G009082P05AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (96294619509375000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 96294619509375000000 ≤ (13413510514117000493 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G009082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G009082P05AtanPositive.lo = N3.frac (3712183333497434666569008648144421311445913556616986690757102505923454302426792129105232733401904053866056261904630048270484163070842248341314984780365250424444223) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_8f442d8762d9fc0d
  have hBridge10 : q11EdgeS005G009082P05AtanPositive.hi = N3.frac (3712183333522819924896275585551821248994245179507604716039346779582321420099326228662869170505942556827149880404475033895517647556114156352914500182958306459151041) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_45058bf6491bb9dc
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (152178973664 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) ≤ (3712183333497434666569008648144421311445913556616986690757102505923454302426792129105232733401904053866056261904630048270484163070842248341314984780365250424444223 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 951416254084158856959506851468245177218297322243388347242535900057608198229481931381549994905906896959023479503401782819655304447178944079486338006542530849538048 rfl
  have hInt13 : (3712183333497434666569008648144421311445913556616986690757102505923454302426792129105232733401904053866056261904630048270484163070842248341314984780365250424444223 : Int) * 1099511627776 < ((152178973664 : Int)+1) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 25869560661081526808663976275369137376348750433254281919948535657240073605499831415160653605499785363953758066586487996905506069544508985383297661993457469150461951 rfl
  have hBridge14 : (rdn q11EdgeS005G009082P05AtanPositive.lo) = N3.frac (152178973664) 1099511627776 := root129_rdn_cert (152178973664 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((152178973666 : Int)-1) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) < (3712183333522819924896275585551821248994245179507604716039346779582321420099326228662869170505942556827149880404475033895517647556114156352914500182958306459151041 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2041826043846002465412634326237707981170456943472841241167248230969230725983449076309764248630455109936749281665399304001051006254609684334577350041415940954914815 rfl
  have hInt17 : (3712183333522819924896275585551821248994245179507604716039346779582321420099326228662869170505942556827149880404475033895517647556114156352914500182958306459151041 : Int) * 1099511627776 ≤ (152178973666 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 24779150871319683200210848800599674572396590812024829026023823326328451077745864270232439351775237150976032264424490475724110367737078245128206649958584059045085184 rfl
  have hBridge18 : (rup q11EdgeS005G009082P05AtanPositive.hi) = N3.frac (152178973666) 1099511627776 := root129_rup_cert (152178973666 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G009082P05AtanValue.lo = N3.frac (4755592927) (34359738368) := by simp only [q11EdgeS005G009082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G009082P05AtanValue.hi = N3.frac (76089486833) (549755813888) := by simp only [q11EdgeS005G009082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (152178973664 : Int) * 34359738368 = (4755592927 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G009082P05AtanPositive.lo) = q11EdgeS005G009082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (152178973666 : Int) * 549755813888 = (76089486833 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G009082P05AtanPositive.hi) = q11EdgeS005G009082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G009082P05 : EV := ⟨⟨((23768853361 : Rat) / 1099511627776), ((2971106671 : Rat) / 137438953472)⟩, ⟨((312921580387 : Rat) / 2199023255552), ((312921580429 : Rat) / 2199023255552)⟩, ⟨((4755592927 : Rat) / 34359738368), ((76089486833 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS005G009082P05AtU_exact : edge q11EdgeS005G009082P05U q11EdgeS005G009082Y = q11EdgeS005G009082P05 := by
  refine q11Edge082_exact q11EdgeS005G009082P05U q11EdgeS005G009082Y q11EdgeS005G009082P05LogArgument q11EdgeS005G009082P05AtanArgument q11EdgeS005G009082P05LogValue q11EdgeS005G009082P05AtanValue q11EdgeS005G009082P05
    q11EdgeS005G009082P05LogArgument_exact q11EdgeS005G009082P05AtanArgument_exact q11EdgeS005G009082P05LogValue_exact q11EdgeS005G009082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G009082P05U = N3.frac (13413510514117000493) (84328596357669722500) := by simp only [q11EdgeS005G009082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 84328596357669722500 ≤ (13413510514117000493 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G009082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (33731438543067889 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 33731438543067889 ≤ (38517847803750000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G009082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G009082P05LogValue.lo = N3.frac (312921580387) (1099511627776) := by simp only [q11EdgeS005G009082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G009082P05LogValue.hi = N3.frac (312921580429) (1099511627776) := by simp only [q11EdgeS005G009082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (312921580387 : Int) * (2199023255552 : Int) = (312921580387 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082P05LogValue.lo) = N3.frac (312921580387) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (312921580429 : Int) * (2199023255552 : Int) = (312921580429 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082P05LogValue.hi) = N3.frac (312921580429) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G009082P05AtanValue.lo = N3.frac (4755592927) (34359738368) := by simp only [q11EdgeS005G009082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G009082P05AtanValue.hi = N3.frac (76089486833) (549755813888) := by simp only [q11EdgeS005G009082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((312921580387 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1886101675165 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082P05LogValue.lo) - (1 : Rat)) = N3.frac (-1886101675165) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (84328596357669722500 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (37088108899714680515266084864000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (13413510514117000493 : Int) * (-1886101675165 : Int) * (37088108899714680515266084864000 : Int) = (-5059848930103883002130486171269 : Int) * 84328596357669722500 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G009082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082P05LogValue.lo) - (1 : Rat))) = N3.frac (-5059848930103883002130486171269) (37088108899714680515266084864000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (33731438543067889 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (72437712694755235381379072 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (38517847803750000 : Int) * (4755592927 : Int) * (72437712694755235381379072 : Int) = (11448450286173499004765625 : Int) * 33731438543067889 * 34359738368 := by decide +kernel
  have hBridge52 : (q11EdgeS005G009082Y * q11EdgeS005G009082P05AtanValue.lo) = N3.frac (11448450286173499004765625) (72437712694755235381379072) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (37088108899714680515266084864000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (72437712694755235381379072 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (37088108899714680515266084864000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-5059848930103883002130486171269 : Int) * 72437712694755235381379072 + (11448450286173499004765625 : Int) * 37088108899714680515266084864000) * (37088108899714680515266084864000 : Int) = (801757616416948488309513828731 : Int) * 37088108899714680515266084864000 * 72437712694755235381379072 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G009082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS005G009082Y * q11EdgeS005G009082P05AtanValue.lo)) = N3.frac (801757616416948488309513828731) (37088108899714680515266084864000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((312921580429 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1886101675123 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082P05LogValue.hi) - (1 : Rat)) = N3.frac (-1886101675123) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (84328596357669722500 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (185440544498573402576330424320000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (13413510514117000493 : Int) * (-1886101675123 : Int) * (185440544498573402576330424320000 : Int) = (-25299244649956047569059516835639 : Int) * 84328596357669722500 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G009082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082P05LogValue.hi) - (1 : Rat))) = N3.frac (-25299244649956047569059516835639) (185440544498573402576330424320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (33731438543067889 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (1159003403116083766102065152 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (38517847803750000 : Int) * (76089486833 : Int) * (1159003403116083766102065152 : Int) = (183175204581183349563984375 : Int) * 33731438543067889 * 549755813888 := by decide +kernel
  have hBridge72 : (q11EdgeS005G009082Y * q11EdgeS005G009082P05AtanValue.hi) = N3.frac (183175204581183349563984375) (1159003403116083766102065152) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (185440544498573402576330424320000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1159003403116083766102065152 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (185440544498573402576330424320000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-25299244649956047569059516835639 : Int) * 1159003403116083766102065152 + (183175204581183349563984375 : Int) * 185440544498573402576330424320000) * (185440544498573402576330424320000 : Int) = (4008788083033288361177983164361 : Int) * 185440544498573402576330424320000 * 1159003403116083766102065152 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G009082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS005G009082Y * q11EdgeS005G009082P05AtanValue.hi)) = N3.frac (4008788083033288361177983164361) (185440544498573402576330424320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (37088108899714680515266084864000 : Nat) := by decide +kernel
  have hInt79 : (23768853361 : Int) * 37088108899714680515266084864000 ≤ (801757616416948488309513828731 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (801757616416948488309513828731 : Int) * 1099511627776 < ((23768853361 : Int)+1) * 37088108899714680515266084864000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G009082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS005G009082Y * q11EdgeS005G009082P05AtanValue.lo))) = N3.frac (23768853361) 1099511627776 := root129_rdn_cert (23768853361 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (185440544498573402576330424320000 : Nat) := by decide +kernel
  have hInt83 : ((23768853368 : Int)-1) * 185440544498573402576330424320000 < (4008788083033288361177983164361 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (4008788083033288361177983164361 : Int) * 1099511627776 ≤ (23768853368 : Int) * 185440544498573402576330424320000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G009082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS005G009082Y * q11EdgeS005G009082P05AtanValue.hi))) = N3.frac (23768853368) 1099511627776 := root129_rup_cert (23768853368 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G009082P05.g.lo = N3.frac (23768853361) (1099511627776) := by simp only [q11EdgeS005G009082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (23768853361 : Int) * 1099511627776 = (23768853361 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G009082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS005G009082Y * q11EdgeS005G009082P05AtanValue.lo))) = q11EdgeS005G009082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G009082P05.g.hi = N3.frac (2971106671) (137438953472) := by simp only [q11EdgeS005G009082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (23768853368 : Int) * 137438953472 = (2971106671 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G009082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS005G009082Y * q11EdgeS005G009082P05AtanValue.hi))) = q11EdgeS005G009082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G009082P05.l.lo = N3.frac (312921580387) (2199023255552) := by simp only [q11EdgeS005G009082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (312921580387 : Int) * 2199023255552 = (312921580387 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082P05LogValue.lo) = q11EdgeS005G009082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G009082P05.l.hi = N3.frac (312921580429) (2199023255552) := by simp only [q11EdgeS005G009082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (312921580429 : Int) * 2199023255552 = (312921580429 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082P05LogValue.hi) = q11EdgeS005G009082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G009082P05.a.lo = N3.frac (4755592927) (34359738368) := by simp only [q11EdgeS005G009082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (4755592927 : Int) * 34359738368 = (4755592927 : Int) * 34359738368 := by decide +kernel
  have hBridge110 : q11EdgeS005G009082P05AtanValue.lo = q11EdgeS005G009082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G009082P05.a.hi = N3.frac (76089486833) (549755813888) := by simp only [q11EdgeS005G009082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (76089486833 : Int) * 549755813888 = (76089486833 : Int) * 549755813888 := by decide +kernel
  have hBridge115 : q11EdgeS005G009082P05AtanValue.hi = q11EdgeS005G009082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G009082P05_exact : edge (q11EdgeS005G009082X - pinnedEdge 5) q11EdgeS005G009082Y = q11EdgeS005G009082P05 := by
  rw [q11EdgeS005G009082P05U_exact]
  exact q11EdgeS005G009082P05AtU_exact

end Li2Lean.P0.Q11Data
end
