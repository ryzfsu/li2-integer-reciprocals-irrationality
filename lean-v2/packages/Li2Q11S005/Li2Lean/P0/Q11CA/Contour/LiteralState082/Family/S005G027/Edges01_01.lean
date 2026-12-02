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

def q11EdgeS005G027082P01U : Rat := ((-2001057804689789798257 : Rat) / 6852499628122219722500)
def q11EdgeS005G027082P01LogArgument : Rat := ((24415251587607253713545727111035432760238049 : Rat) / 46956751153415159589945964120567977006250000)
def q11EdgeS005G027082P01AtanArgument : Rat := ((-2001057804689789798257 : Rat) / 4517855603037500000000)
theorem q11EdgeS005G027082P01U_exact : q11EdgeS005G027082X - pinnedEdge 1 = q11EdgeS005G027082P01U := by
  have hBridge1 : q11EdgeS005G027082X = N3.frac (1137259111712085195361) (13704999256244439445000) := by simp only [q11EdgeS005G027082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (13704999256244439445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (6852499628122219722500 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1137259111712085195361 : Int) * 32 - (12 : Int) * 13704999256244439445000) * (6852499628122219722500 : Int) = (-2001057804689789798257 : Int) * 13704999256244439445000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G027082X - pinnedEdge 1) = N3.frac (-2001057804689789798257) (6852499628122219722500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G027082P01U = N3.frac (-2001057804689789798257) (6852499628122219722500) := by simp only [q11EdgeS005G027082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (6852499628122219722500 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (6852499628122219722500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-2001057804689789798257 : Int) * 6852499628122219722500 = (-2001057804689789798257 : Int) * 6852499628122219722500 := by decide +kernel
  have hBridge12 : (q11EdgeS005G027082X - pinnedEdge 1) = q11EdgeS005G027082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G027082P01LogArgument_exact : q11EdgeS005G027082P01U ^ 2 + q11EdgeS005G027082Y ^ 2 = q11EdgeS005G027082P01LogArgument := by
  have hBridge1 : q11EdgeS005G027082P01U = N3.frac (-2001057804689789798257) (6852499628122219722500) := by simp only [q11EdgeS005G027082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (6852499628122219722500 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (6852499628122219722500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (46956751153415159589945964120567977006250000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-2001057804689789798257 : Int) * (-2001057804689789798257 : Int) * (46956751153415159589945964120567977006250000 : Int) = (4004232337709920934319320861035432760238049 : Int) * 6852499628122219722500 * 6852499628122219722500 := by decide +kernel
  have hBridge6 : (q11EdgeS005G027082P01U * q11EdgeS005G027082P01U) = N3.frac (4004232337709920934319320861035432760238049) (46956751153415159589945964120567977006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082P01U ^ 2) = (q11EdgeS005G027082P01U * q11EdgeS005G027082P01U) := pow_two q11EdgeS005G027082P01U
  have hBridge8 : (q11EdgeS005G027082P01U ^ 2) = N3.frac (4004232337709920934319320861035432760238049) (46956751153415159589945964120567977006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082Y = N3.frac (1807142241215000000) (2740999851248887889) := by simp only [q11EdgeS005G027082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (7513080184546425534391354259290876321 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1807142241215000000 : Int) * (1807142241215000000 : Int) * (7513080184546425534391354259290876321 : Int) = (3265763079983573244676225000000000000 : Int) * 2740999851248887889 * 2740999851248887889 := by decide +kernel
  have hBridge14 : (q11EdgeS005G027082Y * q11EdgeS005G027082Y) = N3.frac (3265763079983573244676225000000000000) (7513080184546425534391354259290876321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G027082Y ^ 2) = (q11EdgeS005G027082Y * q11EdgeS005G027082Y) := pow_two q11EdgeS005G027082Y
  have hBridge16 : (q11EdgeS005G027082Y ^ 2) = N3.frac (3265763079983573244676225000000000000) (7513080184546425534391354259290876321) := hBridge15.trans hBridge14
  have hInt17 : (46956751153415159589945964120567977006250000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (7513080184546425534391354259290876321 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (46956751153415159589945964120567977006250000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((4004232337709920934319320861035432760238049 : Int) * 7513080184546425534391354259290876321 + (3265763079983573244676225000000000000 : Int) * 46956751153415159589945964120567977006250000) * (46956751153415159589945964120567977006250000 : Int) = (24415251587607253713545727111035432760238049 : Int) * 46956751153415159589945964120567977006250000 * 7513080184546425534391354259290876321 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G027082P01U ^ 2) + (q11EdgeS005G027082Y ^ 2)) = N3.frac (24415251587607253713545727111035432760238049) (46956751153415159589945964120567977006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G027082P01LogArgument = N3.frac (24415251587607253713545727111035432760238049) (46956751153415159589945964120567977006250000) := by simp only [q11EdgeS005G027082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (46956751153415159589945964120567977006250000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (46956751153415159589945964120567977006250000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (24415251587607253713545727111035432760238049 : Int) * 46956751153415159589945964120567977006250000 = (24415251587607253713545727111035432760238049 : Int) * 46956751153415159589945964120567977006250000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G027082P01U ^ 2) + (q11EdgeS005G027082Y ^ 2)) = q11EdgeS005G027082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G027082P01AtanArgument_exact : q11EdgeS005G027082P01U / q11EdgeS005G027082Y = q11EdgeS005G027082P01AtanArgument := by
  have hBridge1 : q11EdgeS005G027082P01U = N3.frac (-2001057804689789798257) (6852499628122219722500) := by simp only [q11EdgeS005G027082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G027082Y = N3.frac (1807142241215000000) (2740999851248887889) := by simp only [q11EdgeS005G027082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (6852499628122219722500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (4517855603037500000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1807142241215000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-2001057804689789798257 : Int) * 2740999851248887889 * (4517855603037500000000 : Int) = (-2001057804689789798257 : Int) * 6852499628122219722500 * (1807142241215000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G027082P01U / q11EdgeS005G027082Y) = N3.frac (-2001057804689789798257) (4517855603037500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G027082P01AtanArgument = N3.frac (-2001057804689789798257) (4517855603037500000000) := by simp only [q11EdgeS005G027082P01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (4517855603037500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (4517855603037500000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-2001057804689789798257 : Int) * 4517855603037500000000 = (-2001057804689789798257 : Int) * 4517855603037500000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G027082P01U / q11EdgeS005G027082Y) = q11EdgeS005G027082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G027082P01LogK : Int := -1
def q11EdgeS005G027082P01LogDown : Rat := ((571693150745 : Rat) / 549755813888)
def q11EdgeS005G027082P01LogUp : Rat := ((1143386301491 : Rat) / 1099511627776)
def q11EdgeS005G027082P01LogY : Rat := ((21937336857 : Rat) / 1121448964633)
theorem q11EdgeS005G027082P01LogK_exact : logRed q11EdgeS005G027082P01LogArgument = q11EdgeS005G027082P01LogK := by
  have hBridge1 : q11EdgeS005G027082P01LogArgument = N3.frac (24415251587607253713545727111035432760238049) (46956751153415159589945964120567977006250000) := by simp only [q11EdgeS005G027082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (46956751153415159589945964120567977006250000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (1286748153088700047113204604648846986834449 : Int) * 24415251587607253713545727111035432760238049 + (-669047136266042175446884684866964732273791 : Int) * 46956751153415159589945964120567977006250000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G027082P01LogArgument.num = (24415251587607253713545727111035432760238049 : Int) ∧ q11EdgeS005G027082P01LogArgument.den = (46956751153415159589945964120567977006250000 : Nat) := N3.canonical hInt2 (1286748153088700047113204604648846986834449) (-669047136266042175446884684866964732273791) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 24415251587607253713545727111035432760238049 := by decide +kernel
  have hInt6 : (24415251587607253713545727111035432760238049 : Nat) < 2 ^ (144 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 24415251587607253713545727111035432760238049 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 145 ≤ 46956751153415159589945964120567977006250000 := by decide +kernel
  have hInt9 : (46956751153415159589945964120567977006250000 : Nat) < 2 ^ (145 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 46956751153415159589945964120567977006250000 = 145 := N3.log2 hInt8 hInt9
  have hInt11 : (-1 : Int) < 0 := by decide +kernel
  have hInt12 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge13 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge13]
  have hBridge16 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge15
  have hBridge17 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge16.trans hBridge14
  have hInt18 : (46956751153415159589945964120567977006250000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (23478375576707579794972982060283988503125000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (24415251587607253713545727111035432760238049 : Int) * 2 * (23478375576707579794972982060283988503125000 : Int) = (24415251587607253713545727111035432760238049 : Int) * 46956751153415159589945964120567977006250000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G027082P01LogArgument / pow2z (-1 : Int)) = N3.frac (24415251587607253713545727111035432760238049) (23478375576707579794972982060283988503125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hBridge24 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge25 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge31 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge24 hBridge25).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
  have hBridge32 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge33 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt34 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge39 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge33).trans (N3.div hInt34 hInt37 hInt35 hInt36 hInt38)
  have hInt40 : 0 < (23478375576707579794972982060283988503125000 : Int) := by decide +kernel
  have hInt41 : 0 < (3 : Int) := by decide +kernel
  have hInt42 : (24415251587607253713545727111035432760238049 : Int) * 3 ≤ (4 : Int) * 23478375576707579794972982060283988503125000 := by decide +kernel
  have hBridge43 : (q11EdgeS005G027082P01LogArgument / pow2z (-1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := by decide +kernel
  have hInt45 : 0 < (23478375576707579794972982060283988503125000 : Int) := by decide +kernel
  have hInt46 : (2 : Int) * 23478375576707579794972982060283988503125000 ≤ (24415251587607253713545727111035432760238049 : Int) * 3 := by decide +kernel
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G027082P01LogArgument / pow2z (-1 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (144 : Int) - 145 = -1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G027082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G027082P01LogArgument.den : Int) = -1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 24415251587607253713545727111035432760238049 : Int) - (Nat.log2 46956751153415159589945964120567977006250000 : Int)) = -1
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS005G027082P01LogArgument (-1) he hBridge43 hBridge47
theorem q11EdgeS005G027082P01LogDown_exact : rdn (q11EdgeS005G027082P01LogArgument / pow2z q11EdgeS005G027082P01LogK) = q11EdgeS005G027082P01LogDown := by
  have hInt1 : (-1 : Int) < 0 := by decide +kernel
  have hInt2 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge3 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge3]
  have hBridge6 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge5
  have hBridge7 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS005G027082P01LogK = pow2z (-1 : Int) := by simp only [q11EdgeS005G027082P01LogK]
  have hBridge9 : pow2z q11EdgeS005G027082P01LogK = N3.frac (1) (2) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS005G027082P01LogArgument = N3.frac (24415251587607253713545727111035432760238049) (46956751153415159589945964120567977006250000) := by simp only [q11EdgeS005G027082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (46956751153415159589945964120567977006250000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (23478375576707579794972982060283988503125000 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (24415251587607253713545727111035432760238049 : Int) * 2 * (23478375576707579794972982060283988503125000 : Int) = (24415251587607253713545727111035432760238049 : Int) * 46956751153415159589945964120567977006250000 * (1 : Int) := by decide +kernel
  have hBridge16 : (q11EdgeS005G027082P01LogArgument / pow2z q11EdgeS005G027082P01LogK) = N3.frac (24415251587607253713545727111035432760238049) (23478375576707579794972982060283988503125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (23478375576707579794972982060283988503125000 : Nat) := by decide +kernel
  have hInt18 : (1143386301490 : Int) * 23478375576707579794972982060283988503125000 ≤ (24415251587607253713545727111035432760238049 : Int) * 1099511627776 := by decide +kernel
  have hInt19 : (24415251587607253713545727111035432760238049 : Int) * 1099511627776 < ((1143386301490 : Int)+1) * 23478375576707579794972982060283988503125000 := by decide +kernel
  have hBridge20 : (rdn (q11EdgeS005G027082P01LogArgument / pow2z q11EdgeS005G027082P01LogK)) = N3.frac (1143386301490) 1099511627776 := root129_rdn_cert (1143386301490 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G027082P01LogDown = N3.frac (571693150745) (549755813888) := by simp only [q11EdgeS005G027082P01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1143386301490 : Int) * 549755813888 = (571693150745 : Int) * 1099511627776 := by decide +kernel
  have hBridge25 : (rdn (q11EdgeS005G027082P01LogArgument / pow2z q11EdgeS005G027082P01LogK)) = q11EdgeS005G027082P01LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS005G027082P01LogUp_exact : rup (q11EdgeS005G027082P01LogArgument / pow2z q11EdgeS005G027082P01LogK) = q11EdgeS005G027082P01LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (2 : Int) := by decide +kernel
  have hBridge8 : ((1 : Rat) / (2 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-1 : Int) < 0 := by decide +kernel
  have hInt10 : (-(-1 : Int)).toNat = 1 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 1 = 2 := by decide +kernel
  have hBridge12 : (2 : Rat) ^ 1 = 2 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-1 : Int) = ((1 : Rat) / (2 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS005G027082P01LogK = pow2z (-1 : Int) := by simp only [q11EdgeS005G027082P01LogK]
  have hBridge16 : pow2z q11EdgeS005G027082P01LogK = N3.frac (1) (2) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS005G027082P01LogArgument = N3.frac (24415251587607253713545727111035432760238049) (46956751153415159589945964120567977006250000) := by simp only [q11EdgeS005G027082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt18 : (46956751153415159589945964120567977006250000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (23478375576707579794972982060283988503125000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (24415251587607253713545727111035432760238049 : Int) * 2 * (23478375576707579794972982060283988503125000 : Int) = (24415251587607253713545727111035432760238049 : Int) * 46956751153415159589945964120567977006250000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G027082P01LogArgument / pow2z q11EdgeS005G027082P01LogK) = N3.frac (24415251587607253713545727111035432760238049) (23478375576707579794972982060283988503125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (23478375576707579794972982060283988503125000 : Nat) := by decide +kernel
  have hInt25 : ((1143386301491 : Int)-1) * 23478375576707579794972982060283988503125000 < (24415251587607253713545727111035432760238049 : Int) * 1099511627776 := by decide +kernel
  have hInt26 : (24415251587607253713545727111035432760238049 : Int) * 1099511627776 ≤ (1143386301491 : Int) * 23478375576707579794972982060283988503125000 := by decide +kernel
  have hBridge27 : (rup (q11EdgeS005G027082P01LogArgument / pow2z q11EdgeS005G027082P01LogK)) = N3.frac (1143386301491) 1099511627776 := root129_rup_cert (1143386301491 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS005G027082P01LogUp = N3.frac (1143386301491) (1099511627776) := by simp only [q11EdgeS005G027082P01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt29 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1143386301491 : Int) * 1099511627776 = (1143386301491 : Int) * 1099511627776 := by decide +kernel
  have hBridge32 : (rup (q11EdgeS005G027082P01LogArgument / pow2z q11EdgeS005G027082P01LogK)) = q11EdgeS005G027082P01LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS005G027082P01LogY_exact : logCoordinate q11EdgeS005G027082P01LogDown = q11EdgeS005G027082P01LogY := by
  have hBridge1 : q11EdgeS005G027082P01LogDown = N3.frac (571693150745) (549755813888) := by simp only [q11EdgeS005G027082P01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((571693150745 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (21937336857 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G027082P01LogDown - (1 : Rat)) = N3.frac (21937336857) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((571693150745 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1121448964633 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G027082P01LogDown + (1 : Rat)) = N3.frac (1121448964633) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1121448964633 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1121448964633 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (21937336857 : Int) * 549755813888 * (1121448964633 : Int) = (21937336857 : Int) * 549755813888 * (1121448964633 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G027082P01LogDown - (1 : Rat)) / (q11EdgeS005G027082P01LogDown + (1 : Rat))) = N3.frac (21937336857) (1121448964633) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G027082P01LogDown = ((q11EdgeS005G027082P01LogDown - (1 : Rat)) / (q11EdgeS005G027082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G027082P01LogDown = N3.frac (21937336857) (1121448964633) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G027082P01LogY = N3.frac (21937336857) (1121448964633) := by simp only [q11EdgeS005G027082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1121448964633 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1121448964633 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (21937336857 : Int) * 1121448964633 = (21937336857 : Int) * 1121448964633 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G027082P01LogDown = q11EdgeS005G027082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G027082P01LogH0 : Rat := ((1211466130843866733678141655983068194383188949951347275924502634344231346353863056155385383159217264519708938028606926404428 : Rat) / 1211311590055091688530519160892300035172778546456597156750918239727493855713354776625390070570681166477481087565203279442865)
def q11EdgeS005G027082P01LogH1 : Rat := ((963377659980508366851217729176686598308597994159251670230355851125970173585117532336572574786225761 : Rat) / 2889469394496562249327929325852564714598573172884033681075878793959403253149596377353264417282876355)
def q11EdgeS005G027082P01LogH2 : Rat := ((153209795921879571528413120284242129348365995461107876765432877865586688608 : Rat) / 765839593515195606404327831593472468117228645134871802150948768782736986065)
def q11EdgeS005G027082P01LogH3 : Rat := ((17403637107840444931873899516864559353807439491671 : Rat) / 121789201321035381085031455146415074989071123897517)
def q11EdgeS005G027082P01LogH4 : Rat := ((13838456803776101948817620 : Rat) / 124507130247366340797644211)
def q11EdgeS005G027082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G027082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G027082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G027082P01LogP1 : Rat := ((481246748377490638449 : Rat) / 1257647780276427684824689)
def q11EdgeS005G027082P01LogP2 : Rat := ((231598432823907788450549209820633637125601 : Rat) / 1581677939234225728377031885018377597260663946721)
def q11EdgeS005G027082P01LogP3 : Rat := ((111455992725828320114183555093451050845991001247816110692832849 : Rat) / 1989193749390118458193059302840188228875918558791874810781685113721394769)
def q11EdgeS005G027082P01LogP4 : Rat := ((53637834086490128514293856936070453109419221230358550006080694781210579897449611201 : Rat) / 2501705103460227055695176905500056029955474608557604918680414540224591561168481711994168326651841)
def q11EdgeS005G027082P01LogP5 : Rat := ((25813033244134705315936683465257997334990390707321990142262138932019457384014483058947403027072311667249 : Rat) / 3146263870272965424754595223096883208240983237549603004547839583707776248606116302923091092391379653188262565104424102449)
def q11EdgeS005G027082P01LogP6 : Rat := ((12422438314499895406866513085832195094216655263636790660238646482378376101349921133801704586408655621306081518812136653456801 : Rat) / 3956891772612717397966495212214930500817127386534561084910627175104354283341628262433812267622195460501508506049393572287367652567158206740563361)
theorem q11EdgeS005G027082P01LogH6_exact : hsum (q11EdgeS005G027082P01LogY ^ 2) 6 0 = q11EdgeS005G027082P01LogH6 := by
  have hBridge1 : q11EdgeS005G027082P01LogY = N3.frac (21937336857) (1121448964633) := by simp only [q11EdgeS005G027082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1121448964633 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1121448964633 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1257647780276427684824689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (21937336857 : Int) * (21937336857 : Int) * (1257647780276427684824689 : Int) = (481246748377490638449 : Int) * 1121448964633 * 1121448964633 := by decide +kernel
  have hBridge6 : (q11EdgeS005G027082P01LogY * q11EdgeS005G027082P01LogY) = N3.frac (481246748377490638449) (1257647780276427684824689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082P01LogY ^ 2) = (q11EdgeS005G027082P01LogY * q11EdgeS005G027082P01LogY) := pow_two q11EdgeS005G027082P01LogY
  have hBridge8 : (q11EdgeS005G027082P01LogY ^ 2) = N3.frac (481246748377490638449) (1257647780276427684824689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082P01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G027082P01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G027082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G027082P01LogH5_exact : hsum (q11EdgeS005G027082P01LogY ^ 2) 5 1 = q11EdgeS005G027082P01LogH5 := by
  have hBridge1 : q11EdgeS005G027082P01LogY = N3.frac (21937336857) (1121448964633) := by simp only [q11EdgeS005G027082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1121448964633 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1121448964633 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1257647780276427684824689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (21937336857 : Int) * (21937336857 : Int) * (1257647780276427684824689 : Int) = (481246748377490638449 : Int) * 1121448964633 * 1121448964633 := by decide +kernel
  have hBridge6 : (q11EdgeS005G027082P01LogY * q11EdgeS005G027082P01LogY) = N3.frac (481246748377490638449) (1257647780276427684824689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082P01LogY ^ 2) = (q11EdgeS005G027082P01LogY * q11EdgeS005G027082P01LogY) := pow_two q11EdgeS005G027082P01LogY
  have hBridge8 : (q11EdgeS005G027082P01LogY ^ 2) = N3.frac (481246748377490638449) (1257647780276427684824689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082P01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G027082P01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G027082P01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G027082P01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1257647780276427684824689 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (481246748377490638449 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1257647780276427684824689 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G027082P01LogY ^ 2) * q11EdgeS005G027082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G027082P01LogY ^ 2) * q11EdgeS005G027082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G027082P01LogY ^ 2) * q11EdgeS005G027082P01LogH6)) = q11EdgeS005G027082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G027082P01LogY ^ 2) 5 0 q11EdgeS005G027082P01LogH6 q11EdgeS005G027082P01LogH5 q11EdgeS005G027082P01LogH6_exact hBridge32
theorem q11EdgeS005G027082P01LogH4_exact : hsum (q11EdgeS005G027082P01LogY ^ 2) 4 2 = q11EdgeS005G027082P01LogH4 := by
  have hBridge1 : q11EdgeS005G027082P01LogY = N3.frac (21937336857) (1121448964633) := by simp only [q11EdgeS005G027082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1121448964633 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1121448964633 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1257647780276427684824689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (21937336857 : Int) * (21937336857 : Int) * (1257647780276427684824689 : Int) = (481246748377490638449 : Int) * 1121448964633 * 1121448964633 := by decide +kernel
  have hBridge6 : (q11EdgeS005G027082P01LogY * q11EdgeS005G027082P01LogY) = N3.frac (481246748377490638449) (1257647780276427684824689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082P01LogY ^ 2) = (q11EdgeS005G027082P01LogY * q11EdgeS005G027082P01LogY) := pow_two q11EdgeS005G027082P01LogY
  have hBridge8 : (q11EdgeS005G027082P01LogY ^ 2) = N3.frac (481246748377490638449) (1257647780276427684824689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082P01LogH4 = N3.frac (13838456803776101948817620) (124507130247366340797644211) := by simp only [q11EdgeS005G027082P01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G027082P01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G027082P01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1257647780276427684824689 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (13834125583040704533071579 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (481246748377490638449 : Int) * (1 : Int) * (13834125583040704533071579 : Int) = (481246748377490638449 : Int) * 1257647780276427684824689 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G027082P01LogY ^ 2) * q11EdgeS005G027082P01LogH5) = N3.frac (481246748377490638449) (13834125583040704533071579) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (13834125583040704533071579 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (124507130247366340797644211 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 13834125583040704533071579 + (481246748377490638449 : Int) * 9) * (124507130247366340797644211 : Int) = (13838456803776101948817620 : Int) * 9 * 13834125583040704533071579 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G027082P01LogY ^ 2) * q11EdgeS005G027082P01LogH5)) = N3.frac (13838456803776101948817620) (124507130247366340797644211) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (124507130247366340797644211 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (124507130247366340797644211 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (13838456803776101948817620 : Int) * 124507130247366340797644211 = (13838456803776101948817620 : Int) * 124507130247366340797644211 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G027082P01LogY ^ 2) * q11EdgeS005G027082P01LogH5)) = q11EdgeS005G027082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G027082P01LogY ^ 2) 4 1 q11EdgeS005G027082P01LogH5 q11EdgeS005G027082P01LogH4 q11EdgeS005G027082P01LogH5_exact hBridge32
theorem q11EdgeS005G027082P01LogH3_exact : hsum (q11EdgeS005G027082P01LogY ^ 2) 3 3 = q11EdgeS005G027082P01LogH3 := by
  have hBridge1 : q11EdgeS005G027082P01LogY = N3.frac (21937336857) (1121448964633) := by simp only [q11EdgeS005G027082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1121448964633 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1121448964633 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1257647780276427684824689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (21937336857 : Int) * (21937336857 : Int) * (1257647780276427684824689 : Int) = (481246748377490638449 : Int) * 1121448964633 * 1121448964633 := by decide +kernel
  have hBridge6 : (q11EdgeS005G027082P01LogY * q11EdgeS005G027082P01LogY) = N3.frac (481246748377490638449) (1257647780276427684824689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082P01LogY ^ 2) = (q11EdgeS005G027082P01LogY * q11EdgeS005G027082P01LogY) := pow_two q11EdgeS005G027082P01LogY
  have hBridge8 : (q11EdgeS005G027082P01LogY ^ 2) = N3.frac (481246748377490638449) (1257647780276427684824689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082P01LogH3 = N3.frac (17403637107840444931873899516864559353807439491671) (121789201321035381085031455146415074989071123897517) := by simp only [q11EdgeS005G027082P01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G027082P01LogH4 = N3.frac (13838456803776101948817620) (124507130247366340797644211) := by simp only [q11EdgeS005G027082P01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1257647780276427684824689 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (124507130247366340797644211 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (17398457331576483012147350735202153569867303413931 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (481246748377490638449 : Int) * (13838456803776101948817620 : Int) * (17398457331576483012147350735202153569867303413931 : Int) = (739968037708845675221254523200826277162296820 : Int) * 1257647780276427684824689 * 124507130247366340797644211 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G027082P01LogY ^ 2) * q11EdgeS005G027082P01LogH4) = N3.frac (739968037708845675221254523200826277162296820) (17398457331576483012147350735202153569867303413931) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (17398457331576483012147350735202153569867303413931 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (121789201321035381085031455146415074989071123897517 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 17398457331576483012147350735202153569867303413931 + (739968037708845675221254523200826277162296820 : Int) * 7) * (121789201321035381085031455146415074989071123897517 : Int) = (17403637107840444931873899516864559353807439491671 : Int) * 7 * 17398457331576483012147350735202153569867303413931 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G027082P01LogY ^ 2) * q11EdgeS005G027082P01LogH4)) = N3.frac (17403637107840444931873899516864559353807439491671) (121789201321035381085031455146415074989071123897517) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (121789201321035381085031455146415074989071123897517 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (121789201321035381085031455146415074989071123897517 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (17403637107840444931873899516864559353807439491671 : Int) * 121789201321035381085031455146415074989071123897517 = (17403637107840444931873899516864559353807439491671 : Int) * 121789201321035381085031455146415074989071123897517 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G027082P01LogY ^ 2) * q11EdgeS005G027082P01LogH4)) = q11EdgeS005G027082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G027082P01LogY ^ 2) 3 2 q11EdgeS005G027082P01LogH4 q11EdgeS005G027082P01LogH3 q11EdgeS005G027082P01LogH4_exact hBridge32
theorem q11EdgeS005G027082P01LogH2_exact : hsum (q11EdgeS005G027082P01LogY ^ 2) 2 4 = q11EdgeS005G027082P01LogH2 := by
  have hBridge1 : q11EdgeS005G027082P01LogY = N3.frac (21937336857) (1121448964633) := by simp only [q11EdgeS005G027082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1121448964633 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1121448964633 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1257647780276427684824689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (21937336857 : Int) * (21937336857 : Int) * (1257647780276427684824689 : Int) = (481246748377490638449 : Int) * 1121448964633 * 1121448964633 := by decide +kernel
  have hBridge6 : (q11EdgeS005G027082P01LogY * q11EdgeS005G027082P01LogY) = N3.frac (481246748377490638449) (1257647780276427684824689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082P01LogY ^ 2) = (q11EdgeS005G027082P01LogY * q11EdgeS005G027082P01LogY) := pow_two q11EdgeS005G027082P01LogY
  have hBridge8 : (q11EdgeS005G027082P01LogY ^ 2) = N3.frac (481246748377490638449) (1257647780276427684824689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082P01LogH2 = N3.frac (153209795921879571528413120284242129348365995461107876765432877865586688608) (765839593515195606404327831593472468117228645134871802150948768782736986065) := by simp only [q11EdgeS005G027082P01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G027082P01LogH3 = N3.frac (17403637107840444931873899516864559353807439491671) (121789201321035381085031455146415074989071123897517) := by simp only [q11EdgeS005G027082P01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1257647780276427684824689 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (121789201321035381085031455146415074989071123897517 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (153167918703039121280865566318694493623445729026974360430189753756547397213 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (481246748377490638449 : Int) * (17403637107840444931873899516864559353807439491671 : Int) * (153167918703039121280865566318694493623445729026974360430189753756547397213 : Int) = (8375443768090049509510793109527144984053286826703267048624821807858279 : Int) * 1257647780276427684824689 * 121789201321035381085031455146415074989071123897517 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G027082P01LogY ^ 2) * q11EdgeS005G027082P01LogH3) = N3.frac (8375443768090049509510793109527144984053286826703267048624821807858279) (153167918703039121280865566318694493623445729026974360430189753756547397213) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (153167918703039121280865566318694493623445729026974360430189753756547397213 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (765839593515195606404327831593472468117228645134871802150948768782736986065 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 153167918703039121280865566318694493623445729026974360430189753756547397213 + (8375443768090049509510793109527144984053286826703267048624821807858279 : Int) * 5) * (765839593515195606404327831593472468117228645134871802150948768782736986065 : Int) = (153209795921879571528413120284242129348365995461107876765432877865586688608 : Int) * 5 * 153167918703039121280865566318694493623445729026974360430189753756547397213 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G027082P01LogY ^ 2) * q11EdgeS005G027082P01LogH3)) = N3.frac (153209795921879571528413120284242129348365995461107876765432877865586688608) (765839593515195606404327831593472468117228645134871802150948768782736986065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (765839593515195606404327831593472468117228645134871802150948768782736986065 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (765839593515195606404327831593472468117228645134871802150948768782736986065 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (153209795921879571528413120284242129348365995461107876765432877865586688608 : Int) * 765839593515195606404327831593472468117228645134871802150948768782736986065 = (153209795921879571528413120284242129348365995461107876765432877865586688608 : Int) * 765839593515195606404327831593472468117228645134871802150948768782736986065 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G027082P01LogY ^ 2) * q11EdgeS005G027082P01LogH3)) = q11EdgeS005G027082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G027082P01LogY ^ 2) 2 3 q11EdgeS005G027082P01LogH3 q11EdgeS005G027082P01LogH2 q11EdgeS005G027082P01LogH3_exact hBridge32
theorem q11EdgeS005G027082P01LogH1_exact : hsum (q11EdgeS005G027082P01LogY ^ 2) 1 5 = q11EdgeS005G027082P01LogH1 := by
  have hBridge1 : q11EdgeS005G027082P01LogY = N3.frac (21937336857) (1121448964633) := by simp only [q11EdgeS005G027082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1121448964633 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1121448964633 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1257647780276427684824689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (21937336857 : Int) * (21937336857 : Int) * (1257647780276427684824689 : Int) = (481246748377490638449 : Int) * 1121448964633 * 1121448964633 := by decide +kernel
  have hBridge6 : (q11EdgeS005G027082P01LogY * q11EdgeS005G027082P01LogY) = N3.frac (481246748377490638449) (1257647780276427684824689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082P01LogY ^ 2) = (q11EdgeS005G027082P01LogY * q11EdgeS005G027082P01LogY) := pow_two q11EdgeS005G027082P01LogY
  have hBridge8 : (q11EdgeS005G027082P01LogY ^ 2) = N3.frac (481246748377490638449) (1257647780276427684824689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082P01LogH1 = N3.frac (963377659980508366851217729176686598308597994159251670230355851125970173585117532336572574786225761) (2889469394496562249327929325852564714598573172884033681075878793959403253149596377353264417282876355) := by simp only [q11EdgeS005G027082P01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G027082P01LogH2 = N3.frac (153209795921879571528413120284242129348365995461107876765432877865586688608) (765839593515195606404327831593472468117228645134871802150948768782736986065) := by simp only [q11EdgeS005G027082P01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1257647780276427684824689 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (765839593515195606404327831593472468117228645134871802150948768782736986065 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (963156464832187416442643108617521571532857724294677893691959597986467751049865459117754805760958785 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (481246748377490638449 : Int) * (153209795921879571528413120284242129348365995461107876765432877865586688608 : Int) * (963156464832187416442643108617521571532857724294677893691959597986467751049865459117754805760958785 : Int) = (73731716106983469524873519721675591913423288191258846132084379834140845084024406272589675088992 : Int) * 1257647780276427684824689 * 765839593515195606404327831593472468117228645134871802150948768782736986065 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G027082P01LogY ^ 2) * q11EdgeS005G027082P01LogH2) = N3.frac (73731716106983469524873519721675591913423288191258846132084379834140845084024406272589675088992) (963156464832187416442643108617521571532857724294677893691959597986467751049865459117754805760958785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (963156464832187416442643108617521571532857724294677893691959597986467751049865459117754805760958785 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2889469394496562249327929325852564714598573172884033681075878793959403253149596377353264417282876355 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 963156464832187416442643108617521571532857724294677893691959597986467751049865459117754805760958785 + (73731716106983469524873519721675591913423288191258846132084379834140845084024406272589675088992 : Int) * 3) * (2889469394496562249327929325852564714598573172884033681075878793959403253149596377353264417282876355 : Int) = (963377659980508366851217729176686598308597994159251670230355851125970173585117532336572574786225761 : Int) * 3 * 963156464832187416442643108617521571532857724294677893691959597986467751049865459117754805760958785 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G027082P01LogY ^ 2) * q11EdgeS005G027082P01LogH2)) = N3.frac (963377659980508366851217729176686598308597994159251670230355851125970173585117532336572574786225761) (2889469394496562249327929325852564714598573172884033681075878793959403253149596377353264417282876355) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2889469394496562249327929325852564714598573172884033681075878793959403253149596377353264417282876355 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2889469394496562249327929325852564714598573172884033681075878793959403253149596377353264417282876355 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (963377659980508366851217729176686598308597994159251670230355851125970173585117532336572574786225761 : Int) * 2889469394496562249327929325852564714598573172884033681075878793959403253149596377353264417282876355 = (963377659980508366851217729176686598308597994159251670230355851125970173585117532336572574786225761 : Int) * 2889469394496562249327929325852564714598573172884033681075878793959403253149596377353264417282876355 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G027082P01LogY ^ 2) * q11EdgeS005G027082P01LogH2)) = q11EdgeS005G027082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G027082P01LogY ^ 2) 1 4 q11EdgeS005G027082P01LogH2 q11EdgeS005G027082P01LogH1 q11EdgeS005G027082P01LogH2_exact hBridge32
theorem q11EdgeS005G027082P01LogH0_exact : hsum (q11EdgeS005G027082P01LogY ^ 2) 0 6 = q11EdgeS005G027082P01LogH0 := by
  have hBridge1 : q11EdgeS005G027082P01LogY = N3.frac (21937336857) (1121448964633) := by simp only [q11EdgeS005G027082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1121448964633 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1121448964633 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1257647780276427684824689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (21937336857 : Int) * (21937336857 : Int) * (1257647780276427684824689 : Int) = (481246748377490638449 : Int) * 1121448964633 * 1121448964633 := by decide +kernel
  have hBridge6 : (q11EdgeS005G027082P01LogY * q11EdgeS005G027082P01LogY) = N3.frac (481246748377490638449) (1257647780276427684824689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082P01LogY ^ 2) = (q11EdgeS005G027082P01LogY * q11EdgeS005G027082P01LogY) := pow_two q11EdgeS005G027082P01LogY
  have hBridge8 : (q11EdgeS005G027082P01LogY ^ 2) = N3.frac (481246748377490638449) (1257647780276427684824689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082P01LogH0 = N3.frac (1211466130843866733678141655983068194383188949951347275924502634344231346353863056155385383159217264519708938028606926404428) (1211311590055091688530519160892300035172778546456597156750918239727493855713354776625390070570681166477481087565203279442865) := by simp only [q11EdgeS005G027082P01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G027082P01LogH1 = N3.frac (963377659980508366851217729176686598308597994159251670230355851125970173585117532336572574786225761) (2889469394496562249327929325852564714598573172884033681075878793959403253149596377353264417282876355) := by simp only [q11EdgeS005G027082P01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1257647780276427684824689 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2889469394496562249327929325852564714598573172884033681075878793959403253149596377353264417282876355 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1211311590055091688530519160892300035172778546456597156750918239727493855713354776625390070570681166477481087565203279442865 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (481246748377490638449 : Int) * (963377659980508366851217729176686598308597994159251670230355851125970173585117532336572574786225761 : Int) * (1211311590055091688530519160892300035172778546456597156750918239727493855713354776625390070570681166477481087565203279442865 : Int) = (154540788775045147622495090768159210410403494750119173584394616737490640508279529995312588536098042227850463403646961563 : Int) * 1257647780276427684824689 * 2889469394496562249327929325852564714598573172884033681075878793959403253149596377353264417282876355 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G027082P01LogY ^ 2) * q11EdgeS005G027082P01LogH1) = N3.frac (154540788775045147622495090768159210410403494750119173584394616737490640508279529995312588536098042227850463403646961563) (1211311590055091688530519160892300035172778546456597156750918239727493855713354776625390070570681166477481087565203279442865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1211311590055091688530519160892300035172778546456597156750918239727493855713354776625390070570681166477481087565203279442865 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1211311590055091688530519160892300035172778546456597156750918239727493855713354776625390070570681166477481087565203279442865 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1211311590055091688530519160892300035172778546456597156750918239727493855713354776625390070570681166477481087565203279442865 + (154540788775045147622495090768159210410403494750119173584394616737490640508279529995312588536098042227850463403646961563 : Int) * 1) * (1211311590055091688530519160892300035172778546456597156750918239727493855713354776625390070570681166477481087565203279442865 : Int) = (1211466130843866733678141655983068194383188949951347275924502634344231346353863056155385383159217264519708938028606926404428 : Int) * 1 * 1211311590055091688530519160892300035172778546456597156750918239727493855713354776625390070570681166477481087565203279442865 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G027082P01LogY ^ 2) * q11EdgeS005G027082P01LogH1)) = N3.frac (1211466130843866733678141655983068194383188949951347275924502634344231346353863056155385383159217264519708938028606926404428) (1211311590055091688530519160892300035172778546456597156750918239727493855713354776625390070570681166477481087565203279442865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1211311590055091688530519160892300035172778546456597156750918239727493855713354776625390070570681166477481087565203279442865 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1211311590055091688530519160892300035172778546456597156750918239727493855713354776625390070570681166477481087565203279442865 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1211466130843866733678141655983068194383188949951347275924502634344231346353863056155385383159217264519708938028606926404428 : Int) * 1211311590055091688530519160892300035172778546456597156750918239727493855713354776625390070570681166477481087565203279442865 = (1211466130843866733678141655983068194383188949951347275924502634344231346353863056155385383159217264519708938028606926404428 : Int) * 1211311590055091688530519160892300035172778546456597156750918239727493855713354776625390070570681166477481087565203279442865 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G027082P01LogY ^ 2) * q11EdgeS005G027082P01LogH1)) = q11EdgeS005G027082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G027082P01LogY ^ 2) 0 5 q11EdgeS005G027082P01LogH1 q11EdgeS005G027082P01LogH0 q11EdgeS005G027082P01LogH1_exact hBridge32
theorem q11EdgeS005G027082P01LogP0_exact : (q11EdgeS005G027082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G027082P01LogP0 := by
  have hBridge1 : q11EdgeS005G027082P01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G027082P01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G027082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G027082P01LogP1_exact : (q11EdgeS005G027082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G027082P01LogP1 := by
  have hBridge1 : q11EdgeS005G027082P01LogP1 = N3.frac (481246748377490638449) (1257647780276427684824689) := by simp only [q11EdgeS005G027082P01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G027082P01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G027082P01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G027082P01LogY = N3.frac (21937336857) (1121448964633) := by simp only [q11EdgeS005G027082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1121448964633 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1121448964633 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1257647780276427684824689 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (21937336857 : Int) * (21937336857 : Int) * (1257647780276427684824689 : Int) = (481246748377490638449 : Int) * 1121448964633 * 1121448964633 := by decide +kernel
  have hBridge8 : (q11EdgeS005G027082P01LogY * q11EdgeS005G027082P01LogY) = N3.frac (481246748377490638449) (1257647780276427684824689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082P01LogY ^ 2) = (q11EdgeS005G027082P01LogY * q11EdgeS005G027082P01LogY) := pow_two q11EdgeS005G027082P01LogY
  have hBridge10 : (q11EdgeS005G027082P01LogY ^ 2) = N3.frac (481246748377490638449) (1257647780276427684824689) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1257647780276427684824689 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1257647780276427684824689 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (481246748377490638449 : Int) * (1257647780276427684824689 : Int) = (481246748377490638449 : Int) * 1 * 1257647780276427684824689 := by decide +kernel
  have hBridge15 : (q11EdgeS005G027082P01LogP0 * (q11EdgeS005G027082P01LogY ^ 2)) = N3.frac (481246748377490638449) (1257647780276427684824689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1257647780276427684824689 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1257647780276427684824689 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (481246748377490638449 : Int) * 1257647780276427684824689 = (481246748377490638449 : Int) * 1257647780276427684824689 := by decide +kernel
  have hBridge19 : (q11EdgeS005G027082P01LogP0 * (q11EdgeS005G027082P01LogY ^ 2)) = q11EdgeS005G027082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082P01LogY ^ 2) 0 q11EdgeS005G027082P01LogP0 q11EdgeS005G027082P01LogP1 q11EdgeS005G027082P01LogP0_exact hBridge19
theorem q11EdgeS005G027082P01LogP2_exact : (q11EdgeS005G027082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G027082P01LogP2 := by
  have hBridge1 : q11EdgeS005G027082P01LogP2 = N3.frac (231598432823907788450549209820633637125601) (1581677939234225728377031885018377597260663946721) := by simp only [q11EdgeS005G027082P01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G027082P01LogP1 = N3.frac (481246748377490638449) (1257647780276427684824689) := by simp only [q11EdgeS005G027082P01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G027082P01LogY = N3.frac (21937336857) (1121448964633) := by simp only [q11EdgeS005G027082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1121448964633 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1121448964633 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1257647780276427684824689 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (21937336857 : Int) * (21937336857 : Int) * (1257647780276427684824689 : Int) = (481246748377490638449 : Int) * 1121448964633 * 1121448964633 := by decide +kernel
  have hBridge8 : (q11EdgeS005G027082P01LogY * q11EdgeS005G027082P01LogY) = N3.frac (481246748377490638449) (1257647780276427684824689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082P01LogY ^ 2) = (q11EdgeS005G027082P01LogY * q11EdgeS005G027082P01LogY) := pow_two q11EdgeS005G027082P01LogY
  have hBridge10 : (q11EdgeS005G027082P01LogY ^ 2) = N3.frac (481246748377490638449) (1257647780276427684824689) := hBridge9.trans hBridge8
  have hInt11 : (1257647780276427684824689 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1257647780276427684824689 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1581677939234225728377031885018377597260663946721 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (481246748377490638449 : Int) * (481246748377490638449 : Int) * (1581677939234225728377031885018377597260663946721 : Int) = (231598432823907788450549209820633637125601 : Int) * 1257647780276427684824689 * 1257647780276427684824689 := by decide +kernel
  have hBridge15 : (q11EdgeS005G027082P01LogP1 * (q11EdgeS005G027082P01LogY ^ 2)) = N3.frac (231598432823907788450549209820633637125601) (1581677939234225728377031885018377597260663946721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1581677939234225728377031885018377597260663946721 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1581677939234225728377031885018377597260663946721 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (231598432823907788450549209820633637125601 : Int) * 1581677939234225728377031885018377597260663946721 = (231598432823907788450549209820633637125601 : Int) * 1581677939234225728377031885018377597260663946721 := by decide +kernel
  have hBridge19 : (q11EdgeS005G027082P01LogP1 * (q11EdgeS005G027082P01LogY ^ 2)) = q11EdgeS005G027082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082P01LogY ^ 2) 1 q11EdgeS005G027082P01LogP1 q11EdgeS005G027082P01LogP2 q11EdgeS005G027082P01LogP1_exact hBridge19
theorem q11EdgeS005G027082P01LogP3_exact : (q11EdgeS005G027082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G027082P01LogP3 := by
  have hBridge1 : q11EdgeS005G027082P01LogP3 = N3.frac (111455992725828320114183555093451050845991001247816110692832849) (1989193749390118458193059302840188228875918558791874810781685113721394769) := by simp only [q11EdgeS005G027082P01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G027082P01LogP2 = N3.frac (231598432823907788450549209820633637125601) (1581677939234225728377031885018377597260663946721) := by simp only [q11EdgeS005G027082P01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G027082P01LogY = N3.frac (21937336857) (1121448964633) := by simp only [q11EdgeS005G027082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1121448964633 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1121448964633 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1257647780276427684824689 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (21937336857 : Int) * (21937336857 : Int) * (1257647780276427684824689 : Int) = (481246748377490638449 : Int) * 1121448964633 * 1121448964633 := by decide +kernel
  have hBridge8 : (q11EdgeS005G027082P01LogY * q11EdgeS005G027082P01LogY) = N3.frac (481246748377490638449) (1257647780276427684824689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082P01LogY ^ 2) = (q11EdgeS005G027082P01LogY * q11EdgeS005G027082P01LogY) := pow_two q11EdgeS005G027082P01LogY
  have hBridge10 : (q11EdgeS005G027082P01LogY ^ 2) = N3.frac (481246748377490638449) (1257647780276427684824689) := hBridge9.trans hBridge8
  have hInt11 : (1581677939234225728377031885018377597260663946721 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1257647780276427684824689 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1989193749390118458193059302840188228875918558791874810781685113721394769 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (231598432823907788450549209820633637125601 : Int) * (481246748377490638449 : Int) * (1989193749390118458193059302840188228875918558791874810781685113721394769 : Int) = (111455992725828320114183555093451050845991001247816110692832849 : Int) * 1581677939234225728377031885018377597260663946721 * 1257647780276427684824689 := by decide +kernel
  have hBridge15 : (q11EdgeS005G027082P01LogP2 * (q11EdgeS005G027082P01LogY ^ 2)) = N3.frac (111455992725828320114183555093451050845991001247816110692832849) (1989193749390118458193059302840188228875918558791874810781685113721394769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1989193749390118458193059302840188228875918558791874810781685113721394769 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1989193749390118458193059302840188228875918558791874810781685113721394769 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (111455992725828320114183555093451050845991001247816110692832849 : Int) * 1989193749390118458193059302840188228875918558791874810781685113721394769 = (111455992725828320114183555093451050845991001247816110692832849 : Int) * 1989193749390118458193059302840188228875918558791874810781685113721394769 := by decide +kernel
  have hBridge19 : (q11EdgeS005G027082P01LogP2 * (q11EdgeS005G027082P01LogY ^ 2)) = q11EdgeS005G027082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082P01LogY ^ 2) 2 q11EdgeS005G027082P01LogP2 q11EdgeS005G027082P01LogP3 q11EdgeS005G027082P01LogP2_exact hBridge19
theorem q11EdgeS005G027082P01LogP4_exact : (q11EdgeS005G027082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G027082P01LogP4 := by
  have hBridge1 : q11EdgeS005G027082P01LogP4 = N3.frac (53637834086490128514293856936070453109419221230358550006080694781210579897449611201) (2501705103460227055695176905500056029955474608557604918680414540224591561168481711994168326651841) := by simp only [q11EdgeS005G027082P01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G027082P01LogP3 = N3.frac (111455992725828320114183555093451050845991001247816110692832849) (1989193749390118458193059302840188228875918558791874810781685113721394769) := by simp only [q11EdgeS005G027082P01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G027082P01LogY = N3.frac (21937336857) (1121448964633) := by simp only [q11EdgeS005G027082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1121448964633 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1121448964633 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1257647780276427684824689 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (21937336857 : Int) * (21937336857 : Int) * (1257647780276427684824689 : Int) = (481246748377490638449 : Int) * 1121448964633 * 1121448964633 := by decide +kernel
  have hBridge8 : (q11EdgeS005G027082P01LogY * q11EdgeS005G027082P01LogY) = N3.frac (481246748377490638449) (1257647780276427684824689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082P01LogY ^ 2) = (q11EdgeS005G027082P01LogY * q11EdgeS005G027082P01LogY) := pow_two q11EdgeS005G027082P01LogY
  have hBridge10 : (q11EdgeS005G027082P01LogY ^ 2) = N3.frac (481246748377490638449) (1257647780276427684824689) := hBridge9.trans hBridge8
  have hInt11 : (1989193749390118458193059302840188228875918558791874810781685113721394769 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1257647780276427684824689 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2501705103460227055695176905500056029955474608557604918680414540224591561168481711994168326651841 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (111455992725828320114183555093451050845991001247816110692832849 : Int) * (481246748377490638449 : Int) * (2501705103460227055695176905500056029955474608557604918680414540224591561168481711994168326651841 : Int) = (53637834086490128514293856936070453109419221230358550006080694781210579897449611201 : Int) * 1989193749390118458193059302840188228875918558791874810781685113721394769 * 1257647780276427684824689 := by decide +kernel
  have hBridge15 : (q11EdgeS005G027082P01LogP3 * (q11EdgeS005G027082P01LogY ^ 2)) = N3.frac (53637834086490128514293856936070453109419221230358550006080694781210579897449611201) (2501705103460227055695176905500056029955474608557604918680414540224591561168481711994168326651841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2501705103460227055695176905500056029955474608557604918680414540224591561168481711994168326651841 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2501705103460227055695176905500056029955474608557604918680414540224591561168481711994168326651841 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (53637834086490128514293856936070453109419221230358550006080694781210579897449611201 : Int) * 2501705103460227055695176905500056029955474608557604918680414540224591561168481711994168326651841 = (53637834086490128514293856936070453109419221230358550006080694781210579897449611201 : Int) * 2501705103460227055695176905500056029955474608557604918680414540224591561168481711994168326651841 := by decide +kernel
  have hBridge19 : (q11EdgeS005G027082P01LogP3 * (q11EdgeS005G027082P01LogY ^ 2)) = q11EdgeS005G027082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082P01LogY ^ 2) 3 q11EdgeS005G027082P01LogP3 q11EdgeS005G027082P01LogP4 q11EdgeS005G027082P01LogP3_exact hBridge19
theorem q11EdgeS005G027082P01LogP5_exact : (q11EdgeS005G027082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G027082P01LogP5 := by
  have hBridge1 : q11EdgeS005G027082P01LogP5 = N3.frac (25813033244134705315936683465257997334990390707321990142262138932019457384014483058947403027072311667249) (3146263870272965424754595223096883208240983237549603004547839583707776248606116302923091092391379653188262565104424102449) := by simp only [q11EdgeS005G027082P01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G027082P01LogP4 = N3.frac (53637834086490128514293856936070453109419221230358550006080694781210579897449611201) (2501705103460227055695176905500056029955474608557604918680414540224591561168481711994168326651841) := by simp only [q11EdgeS005G027082P01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G027082P01LogY = N3.frac (21937336857) (1121448964633) := by simp only [q11EdgeS005G027082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1121448964633 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1121448964633 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1257647780276427684824689 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (21937336857 : Int) * (21937336857 : Int) * (1257647780276427684824689 : Int) = (481246748377490638449 : Int) * 1121448964633 * 1121448964633 := by decide +kernel
  have hBridge8 : (q11EdgeS005G027082P01LogY * q11EdgeS005G027082P01LogY) = N3.frac (481246748377490638449) (1257647780276427684824689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082P01LogY ^ 2) = (q11EdgeS005G027082P01LogY * q11EdgeS005G027082P01LogY) := pow_two q11EdgeS005G027082P01LogY
  have hBridge10 : (q11EdgeS005G027082P01LogY ^ 2) = N3.frac (481246748377490638449) (1257647780276427684824689) := hBridge9.trans hBridge8
  have hInt11 : (2501705103460227055695176905500056029955474608557604918680414540224591561168481711994168326651841 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1257647780276427684824689 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3146263870272965424754595223096883208240983237549603004547839583707776248606116302923091092391379653188262565104424102449 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (53637834086490128514293856936070453109419221230358550006080694781210579897449611201 : Int) * (481246748377490638449 : Int) * (3146263870272965424754595223096883208240983237549603004547839583707776248606116302923091092391379653188262565104424102449 : Int) = (25813033244134705315936683465257997334990390707321990142262138932019457384014483058947403027072311667249 : Int) * 2501705103460227055695176905500056029955474608557604918680414540224591561168481711994168326651841 * 1257647780276427684824689 := by decide +kernel
  have hBridge15 : (q11EdgeS005G027082P01LogP4 * (q11EdgeS005G027082P01LogY ^ 2)) = N3.frac (25813033244134705315936683465257997334990390707321990142262138932019457384014483058947403027072311667249) (3146263870272965424754595223096883208240983237549603004547839583707776248606116302923091092391379653188262565104424102449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3146263870272965424754595223096883208240983237549603004547839583707776248606116302923091092391379653188262565104424102449 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3146263870272965424754595223096883208240983237549603004547839583707776248606116302923091092391379653188262565104424102449 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (25813033244134705315936683465257997334990390707321990142262138932019457384014483058947403027072311667249 : Int) * 3146263870272965424754595223096883208240983237549603004547839583707776248606116302923091092391379653188262565104424102449 = (25813033244134705315936683465257997334990390707321990142262138932019457384014483058947403027072311667249 : Int) * 3146263870272965424754595223096883208240983237549603004547839583707776248606116302923091092391379653188262565104424102449 := by decide +kernel
  have hBridge19 : (q11EdgeS005G027082P01LogP4 * (q11EdgeS005G027082P01LogY ^ 2)) = q11EdgeS005G027082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082P01LogY ^ 2) 4 q11EdgeS005G027082P01LogP4 q11EdgeS005G027082P01LogP5 q11EdgeS005G027082P01LogP4_exact hBridge19
theorem q11EdgeS005G027082P01LogP6_exact : (q11EdgeS005G027082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G027082P01LogP6 := by
  have hBridge1 : q11EdgeS005G027082P01LogP6 = N3.frac (12422438314499895406866513085832195094216655263636790660238646482378376101349921133801704586408655621306081518812136653456801) (3956891772612717397966495212214930500817127386534561084910627175104354283341628262433812267622195460501508506049393572287367652567158206740563361) := by simp only [q11EdgeS005G027082P01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G027082P01LogP5 = N3.frac (25813033244134705315936683465257997334990390707321990142262138932019457384014483058947403027072311667249) (3146263870272965424754595223096883208240983237549603004547839583707776248606116302923091092391379653188262565104424102449) := by simp only [q11EdgeS005G027082P01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G027082P01LogY = N3.frac (21937336857) (1121448964633) := by simp only [q11EdgeS005G027082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1121448964633 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1121448964633 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1257647780276427684824689 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (21937336857 : Int) * (21937336857 : Int) * (1257647780276427684824689 : Int) = (481246748377490638449 : Int) * 1121448964633 * 1121448964633 := by decide +kernel
  have hBridge8 : (q11EdgeS005G027082P01LogY * q11EdgeS005G027082P01LogY) = N3.frac (481246748377490638449) (1257647780276427684824689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082P01LogY ^ 2) = (q11EdgeS005G027082P01LogY * q11EdgeS005G027082P01LogY) := pow_two q11EdgeS005G027082P01LogY
  have hBridge10 : (q11EdgeS005G027082P01LogY ^ 2) = N3.frac (481246748377490638449) (1257647780276427684824689) := hBridge9.trans hBridge8
  have hInt11 : (3146263870272965424754595223096883208240983237549603004547839583707776248606116302923091092391379653188262565104424102449 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1257647780276427684824689 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3956891772612717397966495212214930500817127386534561084910627175104354283341628262433812267622195460501508506049393572287367652567158206740563361 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (25813033244134705315936683465257997334990390707321990142262138932019457384014483058947403027072311667249 : Int) * (481246748377490638449 : Int) * (3956891772612717397966495212214930500817127386534561084910627175104354283341628262433812267622195460501508506049393572287367652567158206740563361 : Int) = (12422438314499895406866513085832195094216655263636790660238646482378376101349921133801704586408655621306081518812136653456801 : Int) * 3146263870272965424754595223096883208240983237549603004547839583707776248606116302923091092391379653188262565104424102449 * 1257647780276427684824689 := by decide +kernel
  have hBridge15 : (q11EdgeS005G027082P01LogP5 * (q11EdgeS005G027082P01LogY ^ 2)) = N3.frac (12422438314499895406866513085832195094216655263636790660238646482378376101349921133801704586408655621306081518812136653456801) (3956891772612717397966495212214930500817127386534561084910627175104354283341628262433812267622195460501508506049393572287367652567158206740563361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3956891772612717397966495212214930500817127386534561084910627175104354283341628262433812267622195460501508506049393572287367652567158206740563361 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3956891772612717397966495212214930500817127386534561084910627175104354283341628262433812267622195460501508506049393572287367652567158206740563361 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (12422438314499895406866513085832195094216655263636790660238646482378376101349921133801704586408655621306081518812136653456801 : Int) * 3956891772612717397966495212214930500817127386534561084910627175104354283341628262433812267622195460501508506049393572287367652567158206740563361 = (12422438314499895406866513085832195094216655263636790660238646482378376101349921133801704586408655621306081518812136653456801 : Int) * 3956891772612717397966495212214930500817127386534561084910627175104354283341628262433812267622195460501508506049393572287367652567158206740563361 := by decide +kernel
  have hBridge19 : (q11EdgeS005G027082P01LogP5 * (q11EdgeS005G027082P01LogY ^ 2)) = q11EdgeS005G027082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082P01LogY ^ 2) 5 q11EdgeS005G027082P01LogP5 q11EdgeS005G027082P01LogP6 q11EdgeS005G027082P01LogP5_exact hBridge19
def q11EdgeS005G027082P01LogPositive : QI := ⟨((-179775370457 : Rat) / 274877906944), ((-359550740913 : Rat) / 549755813888)⟩
theorem q11EdgeS005G027082P01LogPositive_exact : logPos q11EdgeS005G027082P01LogArgument q11EdgeS005G027082P01LogK = q11EdgeS005G027082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G027082P01LogArgument q11EdgeS005G027082P01LogK q11EdgeS005G027082P01LogDown q11EdgeS005G027082P01LogUp q11EdgeS005G027082P01LogY q11EdgeS005G027082P01LogH0 q11EdgeS005G027082P01LogP6 q11EdgeS005G027082P01LogPositive
    q11EdgeS005G027082P01LogDown_exact q11EdgeS005G027082P01LogUp_exact q11EdgeS005G027082P01LogY_exact q11EdgeS005G027082P01LogH0_exact q11EdgeS005G027082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G027082P01LogDown = N3.frac (571693150745) (549755813888) := by simp only [q11EdgeS005G027082P01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G027082P01LogUp = N3.frac (1143386301491) (1099511627776) := by simp only [q11EdgeS005G027082P01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G027082P01LogY = N3.frac (21937336857) (1121448964633) := by simp only [q11EdgeS005G027082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G027082P01LogH0 = N3.frac (1211466130843866733678141655983068194383188949951347275924502634344231346353863056155385383159217264519708938028606926404428) (1211311590055091688530519160892300035172778546456597156750918239727493855713354776625390070570681166477481087565203279442865) := by simp only [q11EdgeS005G027082P01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G027082P01LogP6 = N3.frac (12422438314499895406866513085832195094216655263636790660238646482378376101349921133801704586408655621306081518812136653456801) (3956891772612717397966495212214930500817127386534561084910627175104354283341628262433812267622195460501508506049393572287367652567158206740563361) := by simp only [q11EdgeS005G027082P01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (571693150745 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G027082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (1121448964633 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 1121448964633 ≤ (21937336857 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G027082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1121448964633 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1211311590055091688530519160892300035172778546456597156750918239727493855713354776625390070570681166477481087565203279442865 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1358424128515235513532434434204637818866501984189545572310688866214432872553610805877548684341249197591723873359836028609377127329193545 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (21937336857 : Int) * (1211466130843866733678141655983068194383188949951347275924502634344231346353863056155385383159217264519708938028606926404428 : Int) * (1358424128515235513532434434204637818866501984189545572310688866214432872553610805877548684341249197591723873359836028609377127329193545 : Int) = (26576340603168342209113700125064376468586771332962818952945140389793300339703332586128196485017763996218929289127287646977344852402796 : Int) * 1121448964633 * 1211311590055091688530519160892300035172778546456597156750918239727493855713354776625390070570681166477481087565203279442865 := by decide +kernel
  have hBridge21 : (q11EdgeS005G027082P01LogY * q11EdgeS005G027082P01LogH0) = N3.frac (26576340603168342209113700125064376468586771332962818952945140389793300339703332586128196485017763996218929289127287646977344852402796) (1358424128515235513532434434204637818866501984189545572310688866214432872553610805877548684341249197591723873359836028609377127329193545) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1358424128515235513532434434204637818866501984189545572310688866214432872553610805877548684341249197591723873359836028609377127329193545 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1358424128515235513532434434204637818866501984189545572310688866214432872553610805877548684341249197591723873359836028609377127329193545 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (26576340603168342209113700125064376468586771332962818952945140389793300339703332586128196485017763996218929289127287646977344852402796 : Int) * (1358424128515235513532434434204637818866501984189545572310688866214432872553610805877548684341249197591723873359836028609377127329193545 : Int) = (53152681206336684418227400250128752937173542665925637905890280779586600679406665172256392970035527992437858578254575293954689704805592 : Int) * 1 * 1358424128515235513532434434204637818866501984189545572310688866214432872553610805877548684341249197591723873359836028609377127329193545 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G027082P01LogY * q11EdgeS005G027082P01LogH0)) = N3.frac (53152681206336684418227400250128752937173542665925637905890280779586600679406665172256392970035527992437858578254575293954689704805592) (1358424128515235513532434434204637818866501984189545572310688866214432872553610805877548684341249197591723873359836028609377127329193545) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1121448964633 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (3956891772612717397966495212214930500817127386534561084910627175104354283341628262433812267622195460501508506049393572287367652567158206740563361 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (4437452181561367991238151875362185424805419668102452714544116044859451704783487734334769576216005007989769361043735038799193695516455235448313742836584611513 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (21937336857 : Int) * (12422438314499895406866513085832195094216655263636790660238646482378376101349921133801704586408655621306081518812136653456801 : Int) * (4437452181561367991238151875362185424805419668102452714544116044859451704783487734334769576216005007989769361043735038799193695516455235448313742836584611513 : Int) = (272515213890487513031697768396899417957573619058242419612046623893672551067951592342591362552848542225098136580884024266798517034614457 : Int) * 1121448964633 * 3956891772612717397966495212214930500817127386534561084910627175104354283341628262433812267622195460501508506049393572287367652567158206740563361 := by decide +kernel
  have hBridge31 : (q11EdgeS005G027082P01LogY * q11EdgeS005G027082P01LogP6) = N3.frac (272515213890487513031697768396899417957573619058242419612046623893672551067951592342591362552848542225098136580884024266798517034614457) (4437452181561367991238151875362185424805419668102452714544116044859451704783487734334769576216005007989769361043735038799193695516455235448313742836584611513) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1121448964633 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1121448964633 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1257647780276427684824689 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (21937336857 : Int) * (21937336857 : Int) * (1257647780276427684824689 : Int) = (481246748377490638449 : Int) * 1121448964633 * 1121448964633 := by decide +kernel
  have hBridge36 : (q11EdgeS005G027082P01LogY * q11EdgeS005G027082P01LogY) = N3.frac (481246748377490638449) (1257647780276427684824689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G027082P01LogY ^ 2) = (q11EdgeS005G027082P01LogY * q11EdgeS005G027082P01LogY) := pow_two q11EdgeS005G027082P01LogY
  have hBridge38 : (q11EdgeS005G027082P01LogY ^ 2) = N3.frac (481246748377490638449) (1257647780276427684824689) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1257647780276427684824689 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1257647780276427684824689 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 1257647780276427684824689 - (481246748377490638449 : Int) * 1) * (1257647780276427684824689 : Int) = (1257166533528050194186240 : Int) * 1 * 1257647780276427684824689 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G027082P01LogY ^ 2)) = N3.frac (1257166533528050194186240) (1257647780276427684824689) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (4437452181561367991238151875362185424805419668102452714544116044859451704783487734334769576216005007989769361043735038799193695516455235448313742836584611513 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1257647780276427684824689 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (4435754162873665436560491260441636959946498998128978707079743694925871845233163043771691796520831278241287063188271418745233650243763124486190219466459054080 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (1257166533528050194186240 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (272515213890487513031697768396899417957573619058242419612046623893672551067951592342591362552848542225098136580884024266798517034614457 : Int) * 1257647780276427684824689 * (4435754162873665436560491260441636959946498998128978707079743694925871845233163043771691796520831278241287063188271418745233650243763124486190219466459054080 : Int) = (272515213890487513031697768396899417957573619058242419612046623893672551067951592342591362552848542225098136580884024266798517034614457 : Int) * 4437452181561367991238151875362185424805419668102452714544116044859451704783487734334769576216005007989769361043735038799193695516455235448313742836584611513 * (1257166533528050194186240 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G027082P01LogY * q11EdgeS005G027082P01LogP6) / ((1 : Rat) - (q11EdgeS005G027082P01LogY ^ 2))) = N3.frac (272515213890487513031697768396899417957573619058242419612046623893672551067951592342591362552848542225098136580884024266798517034614457) (4435754162873665436560491260441636959946498998128978707079743694925871845233163043771691796520831278241287063188271418745233650243763124486190219466459054080) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (4435754162873665436560491260441636959946498998128978707079743694925871845233163043771691796520831278241287063188271418745233650243763124486190219466459054080 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (2217877081436832718280245630220818479973249499064489353539871847462935922616581521885845898260415639120643531594135709372616825121881562243095109733229527040 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (272515213890487513031697768396899417957573619058242419612046623893672551067951592342591362552848542225098136580884024266798517034614457 : Int) * (2217877081436832718280245630220818479973249499064489353539871847462935922616581521885845898260415639120643531594135709372616825121881562243095109733229527040 : Int) = (272515213890487513031697768396899417957573619058242419612046623893672551067951592342591362552848542225098136580884024266798517034614457 : Int) * 1 * 4435754162873665436560491260441636959946498998128978707079743694925871845233163043771691796520831278241287063188271418745233650243763124486190219466459054080 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G027082P01LogY * q11EdgeS005G027082P01LogP6) / ((1 : Rat) - (q11EdgeS005G027082P01LogY ^ 2)))) = N3.frac (272515213890487513031697768396899417957573619058242419612046623893672551067951592342591362552848542225098136580884024266798517034614457) (2217877081436832718280245630220818479973249499064489353539871847462935922616581521885845898260415639120643531594135709372616825121881562243095109733229527040) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (-1 : Rat) = N3.frac (-1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-1 : Int)
  have hBridge60 : (q11EdgeS005G027082P01LogK : Rat) = (-1 : Rat) := by simp only [q11EdgeS005G027082P01LogK, Int.cast_ofNat, Int.cast_neg, Int.cast_one]
  have hBridge61 : (q11EdgeS005G027082P01LogK : Rat) = N3.frac (-1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (-1 : Int) * 1 < (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (q11EdgeS005G027082P01LogK : Rat) < (0 : Rat) := by simpa only [hBridge61, hBridge1] using N3.lt hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1143386301491 : Int) * 549755813888 - (571693150745 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge70 : (q11EdgeS005G027082P01LogUp - q11EdgeS005G027082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1143386301490 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (571693150745 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 549755813888 * (1143386301490 : Int) = (1 : Int) * 1099511627776 * (571693150745 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G027082P01LogUp - q11EdgeS005G027082P01LogDown) / q11EdgeS005G027082P01LogDown) = N3.frac (1) (1143386301490) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1358424128515235513532434434204637818866501984189545572310688866214432872553610805877548684341249197591723873359836028609377127329193545 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (2217877081436832718280245630220818479973249499064489353539871847462935922616581521885845898260415639120643531594135709372616825121881562243095109733229527040 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (170776535270636119307578913527003022957940211427965680222570132254646066041476777185210134166052004212289551932748449621691495534384880292718323449458673582080 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((53152681206336684418227400250128752937173542665925637905890280779586600679406665172256392970035527992437858578254575293954689704805592 : Int) * 2217877081436832718280245630220818479973249499064489353539871847462935922616581521885845898260415639120643531594135709372616825121881562243095109733229527040 - (272515213890487513031697768396899417957573619058242419612046623893672551067951592342591362552848542225098136580884024266798517034614457 : Int) * 1358424128515235513532434434204637818866501984189545572310688866214432872553610805877548684341249197591723873359836028609377127329193545) * (170776535270636119307578913527003022957940211427965680222570132254646066041476777185210134166052004212289551932748449621691495534384880292718323449458673582080 : Int) = (6682177197989183081309362164759192169285242970702023685356264375127568459825202747225071933253854393422228490764157872467866699708847186354561814039118832219 : Int) * 1358424128515235513532434434204637818866501984189545572310688866214432872553610805877548684341249197591723873359836028609377127329193545 * 2217877081436832718280245630220818479973249499064489353539871847462935922616581521885845898260415639120643531594135709372616825121881562243095109733229527040 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G027082P01LogY * q11EdgeS005G027082P01LogH0)) - ((2 : Rat) * ((q11EdgeS005G027082P01LogY * q11EdgeS005G027082P01LogP6) / ((1 : Rat) - (q11EdgeS005G027082P01LogY ^ 2))))) = N3.frac (6682177197989183081309362164759192169285242970702023685356264375127568459825202747225071933253854393422228490764157872467866699708847186354561814039118832219) (170776535270636119307578913527003022957940211427965680222570132254646066041476777185210134166052004212289551932748449621691495534384880292718323449458673582080) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (-1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G027082P01LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (170776535270636119307578913527003022957940211427965680222570132254646066041476777185210134166052004212289551932748449621691495534384880292718323449458673582080 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (16286519553245174341924563744259168906969090597912376425034535623039824108264615744133962074856949254254298394465298616570615342558372525474388451524608000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((6682177197989183081309362164759192169285242970702023685356264375127568459825202747225071933253854393422228490764157872467866699708847186354561814039118832219 : Int) * 500000000000000000000 + (-346573590279972654709 : Int) * 170776535270636119307578913527003022957940211427965680222570132254646066041476777185210134166052004212289551932748449621691495534384880292718323449458673582080) * (16286519553245174341924563744259168906969090597912376425034535623039824108264615744133962074856949254254298394465298616570615342558372525474388451524608000000000000000000000 : Int) = (-10651693032326536150582585007602295464784264238128790854041726835243155472512355977236065549278323719848029963017796721207720833827062142822363440808113605877455959121861269 : Int) * 170776535270636119307578913527003022957940211427965680222570132254646066041476777185210134166052004212289551932748449621691495534384880292718323449458673582080 * 500000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G027082P01LogY * q11EdgeS005G027082P01LogH0)) - ((2 : Rat) * ((q11EdgeS005G027082P01LogY * q11EdgeS005G027082P01LogP6) / ((1 : Rat) - (q11EdgeS005G027082P01LogY ^ 2))))) + ((q11EdgeS005G027082P01LogK : Rat) * L2.hi)) = N3.frac (-10651693032326536150582585007602295464784264238128790854041726835243155472512355977236065549278323719848029963017796721207720833827062142822363440808113605877455959121861269) (16286519553245174341924563744259168906969090597912376425034535623039824108264615744133962074856949254254298394465298616570615342558372525474388451524608000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1358424128515235513532434434204637818866501984189545572310688866214432872553610805877548684341249197591723873359836028609377127329193545 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (2217877081436832718280245630220818479973249499064489353539871847462935922616581521885845898260415639120643531594135709372616825121881562243095109733229527040 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (170776535270636119307578913527003022957940211427965680222570132254646066041476777185210134166052004212289551932748449621691495534384880292718323449458673582080 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((53152681206336684418227400250128752937173542665925637905890280779586600679406665172256392970035527992437858578254575293954689704805592 : Int) * 2217877081436832718280245630220818479973249499064489353539871847462935922616581521885845898260415639120643531594135709372616825121881562243095109733229527040 + (272515213890487513031697768396899417957573619058242419612046623893672551067951592342591362552848542225098136580884024266798517034614457 : Int) * 1358424128515235513532434434204637818866501984189545572310688866214432872553610805877548684341249197591723873359836028609377127329193545) * (170776535270636119307578913527003022957940211427965680222570132254646066041476777185210134166052004212289551932748449621691495534384880292718323449458673582080 : Int) = (6682177197989183081351329507698327246292124427035146195721730712462537792445457927304697506118318938642987560597296547970531812742303326091648785662449458597 : Int) * 1358424128515235513532434434204637818866501984189545572310688866214432872553610805877548684341249197591723873359836028609377127329193545 * 2217877081436832718280245630220818479973249499064489353539871847462935922616581521885845898260415639120643531594135709372616825121881562243095109733229527040 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G027082P01LogY * q11EdgeS005G027082P01LogH0)) + ((2 : Rat) * ((q11EdgeS005G027082P01LogY * q11EdgeS005G027082P01LogP6) / ((1 : Rat) - (q11EdgeS005G027082P01LogY ^ 2))))) = N3.frac (6682177197989183081351329507698327246292124427035146195721730712462537792445457927304697506118318938642987560597296547970531812742303326091648785662449458597) (170776535270636119307578913527003022957940211427965680222570132254646066041476777185210134166052004212289551932748449621691495534384880292718323449458673582080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (170776535270636119307578913527003022957940211427965680222570132254646066041476777185210134166052004212289551932748449621691495534384880292718323449458673582080 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1143386301490 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (170776535270636119307578913527003022957940211427965680222570132254646066041476777185210134166052004212289551932748449621691495534384880292718323449458673582080 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((6682177197989183081351329507698327246292124427035146195721730712462537792445457927304697506118318938642987560597296547970531812742303326091648785662449458597 : Int) * 1143386301490 + (1 : Int) * 170776535270636119307578913527003022957940211427965680222570132254646066041476777185210134166052004212289551932748449621691495534384880292718323449458673582080) * (170776535270636119307578913527003022957940211427965680222570132254646066041476777185210134166052004212289551932748449621691495534384880292718323449458673582080 : Int) = (6682177198138543393826727589448332272344557917046189979709268819295843695334989025181307923217999608848260971347829565476911112141978081184367226669279649189 : Int) * 170776535270636119307578913527003022957940211427965680222570132254646066041476777185210134166052004212289551932748449621691495534384880292718323449458673582080 * 1143386301490 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G027082P01LogY * q11EdgeS005G027082P01LogH0)) + ((2 : Rat) * ((q11EdgeS005G027082P01LogY * q11EdgeS005G027082P01LogP6) / ((1 : Rat) - (q11EdgeS005G027082P01LogY ^ 2))))) + ((q11EdgeS005G027082P01LogUp - q11EdgeS005G027082P01LogDown) / q11EdgeS005G027082P01LogDown)) = N3.frac (6682177198138543393826727589448332272344557917046189979709268819295843695334989025181307923217999608848260971347829565476911112141978081184367226669279649189) (170776535270636119307578913527003022957940211427965680222570132254646066041476777185210134166052004212289551932748449621691495534384880292718323449458673582080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (-1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G027082P01LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (170776535270636119307578913527003022957940211427965680222570132254646066041476777185210134166052004212289551932748449621691495534384880292718323449458673582080 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (16286519553245174341924563744259168906969090597912376425034535623039824108264615744133962074856949254254298394465298616570615342558372525474388451524608000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((6682177198138543393826727589448332272344557917046189979709268819295843695334989025181307923217999608848260971347829565476911112141978081184367226669279649189 : Int) * 1000000000000000000000 + (-693147180559945309417 : Int) * 170776535270636119307578913527003022957940211427965680222570132254646066041476777185210134166052004212289551932748449621691495534384880292718323449458673582080) * (16286519553245174341924563744259168906969090597912376425034535623039824108264615744133962074856949254254298394465298616570615342558372525474388451524608000000000000000000000 : Int) = (-10651693032312292041172476254401785800023017188809412066303790371353438283130531826176830734061723111726993184114815564169858631720025614764168621532777750654494693228930411 : Int) * 170776535270636119307578913527003022957940211427965680222570132254646066041476777185210134166052004212289551932748449621691495534384880292718323449458673582080 * 1000000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G027082P01LogY * q11EdgeS005G027082P01LogH0)) + ((2 : Rat) * ((q11EdgeS005G027082P01LogY * q11EdgeS005G027082P01LogP6) / ((1 : Rat) - (q11EdgeS005G027082P01LogY ^ 2))))) + ((q11EdgeS005G027082P01LogUp - q11EdgeS005G027082P01LogDown) / q11EdgeS005G027082P01LogDown)) + ((q11EdgeS005G027082P01LogK : Rat) * L2.lo)) = N3.frac (-10651693032312292041172476254401785800023017188809412066303790371353438283130531826176830734061723111726993184114815564169858631720025614764168621532777750654494693228930411) (16286519553245174341924563744259168906969090597912376425034535623039824108264615744133962074856949254254298394465298616570615342558372525474388451524608000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (16286519553245174341924563744259168906969090597912376425034535623039824108264615744133962074856949254254298394465298616570615342558372525474388451524608000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (-719101481828 : Int) * 16286519553245174341924563744259168906969090597912376425034535623039824108264615744133962074856949254254298394465298616570615342558372525474388451524608000000000000000000000 ≤ (-10651693032326536150582585007602295464784264238128790854041726835243155472512355977236065549278323719848029963017796721207720833827062142822363440808113605877455959121861269 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (-10651693032326536150582585007602295464784264238128790854041726835243155472512355977236065549278323719848029963017796721207720833827062142822363440808113605877455959121861269 : Int) * 1099511627776 < ((-719101481828 : Int)+1) * 16286519553245174341924563744259168906969090597912376425034535623039824108264615744133962074856949254254298394465298616570615342558372525474388451524608000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G027082P01LogY * q11EdgeS005G027082P01LogH0)) - ((2 : Rat) * ((q11EdgeS005G027082P01LogY * q11EdgeS005G027082P01LogP6) / ((1 : Rat) - (q11EdgeS005G027082P01LogY ^ 2))))) + ((q11EdgeS005G027082P01LogK : Rat) * L2.hi))) = N3.frac (-719101481828) 1099511627776 := root129_rdn_cert (-719101481828 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (16286519553245174341924563744259168906969090597912376425034535623039824108264615744133962074856949254254298394465298616570615342558372525474388451524608000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((-719101481826 : Int)-1) * 16286519553245174341924563744259168906969090597912376425034535623039824108264615744133962074856949254254298394465298616570615342558372525474388451524608000000000000000000000 < (-10651693032312292041172476254401785800023017188809412066303790371353438283130531826176830734061723111726993184114815564169858631720025614764168621532777750654494693228930411 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (-10651693032312292041172476254401785800023017188809412066303790371353438283130531826176830734061723111726993184114815564169858631720025614764168621532777750654494693228930411 : Int) * 1099511627776 ≤ (-719101481826 : Int) * 16286519553245174341924563744259168906969090597912376425034535623039824108264615744133962074856949254254298394465298616570615342558372525474388451524608000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G027082P01LogY * q11EdgeS005G027082P01LogH0)) + ((2 : Rat) * ((q11EdgeS005G027082P01LogY * q11EdgeS005G027082P01LogP6) / ((1 : Rat) - (q11EdgeS005G027082P01LogY ^ 2))))) + ((q11EdgeS005G027082P01LogUp - q11EdgeS005G027082P01LogDown) / q11EdgeS005G027082P01LogDown)) + ((q11EdgeS005G027082P01LogK : Rat) * L2.lo))) = N3.frac (-719101481826) 1099511627776 := root129_rup_cert (-719101481826 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G027082P01LogPositive.lo = N3.frac (-179775370457) (274877906944) := by simp only [q11EdgeS005G027082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G027082P01LogPositive.hi = N3.frac (-359550740913) (549755813888) := by simp only [q11EdgeS005G027082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (-719101481828 : Int) * 274877906944 = (-179775370457 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G027082P01LogY * q11EdgeS005G027082P01LogH0)) - ((2 : Rat) * ((q11EdgeS005G027082P01LogY * q11EdgeS005G027082P01LogP6) / ((1 : Rat) - (q11EdgeS005G027082P01LogY ^ 2))))) + ((q11EdgeS005G027082P01LogK : Rat) * L2.hi))) = q11EdgeS005G027082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (-719101481826 : Int) * 549755813888 = (-359550740913 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G027082P01LogY * q11EdgeS005G027082P01LogH0)) + ((2 : Rat) * ((q11EdgeS005G027082P01LogY * q11EdgeS005G027082P01LogP6) / ((1 : Rat) - (q11EdgeS005G027082P01LogY ^ 2))))) + ((q11EdgeS005G027082P01LogUp - q11EdgeS005G027082P01LogDown) / q11EdgeS005G027082P01LogDown)) + ((q11EdgeS005G027082P01LogK : Rat) * L2.lo))) = q11EdgeS005G027082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge65), abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G027082P01LogValue : QI := ⟨((-179775370457 : Rat) / 274877906944), ((-359550740913 : Rat) / 549755813888)⟩
theorem q11EdgeS005G027082P01LogValue_exact : logI q11EdgeS005G027082P01LogArgument = q11EdgeS005G027082P01LogValue := by
  refine q11LogI082_exact q11EdgeS005G027082P01LogArgument q11EdgeS005G027082P01LogK q11EdgeS005G027082P01LogPositive q11EdgeS005G027082P01LogValue q11EdgeS005G027082P01LogK_exact q11EdgeS005G027082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G027082P01LogArgument = N3.frac (24415251587607253713545727111035432760238049) (46956751153415159589945964120567977006250000) := by simp only [q11EdgeS005G027082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (46956751153415159589945964120567977006250000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 46956751153415159589945964120567977006250000 < (24415251587607253713545727111035432760238049 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G027082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G027082P01LogPositive.lo = N3.frac (-179775370457) (274877906944) := by simp only [q11EdgeS005G027082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G027082P01LogPositive.hi = N3.frac (-359550740913) (549755813888) := by simp only [q11EdgeS005G027082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G027082P01LogValue.lo = N3.frac (-179775370457) (274877906944) := by simp only [q11EdgeS005G027082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G027082P01LogValue.hi = N3.frac (-359550740913) (549755813888) := by simp only [q11EdgeS005G027082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-179775370457 : Int) * 274877906944 = (-179775370457 : Int) * 274877906944 := by decide +kernel
  have hBridge16 : q11EdgeS005G027082P01LogPositive.lo = q11EdgeS005G027082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-359550740913 : Int) * 549755813888 = (-359550740913 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G027082P01LogPositive.hi = q11EdgeS005G027082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G027082P01AtanMagnitude : Rat := ((2001057804689789798257 : Rat) / 4517855603037500000000)
def q11EdgeS005G027082P01AtanReduced : Rat := ((2001057804689789798257 : Rat) / 4517855603037500000000)
def q11EdgeS005G027082P01AtanRatio : Rat := ((-515739993657920403486 : Rat) / 11036769010764789798257)
def q11EdgeS005G027082P01AtanDown : Rat := ((-3211209953 : Rat) / 68719476736)
def q11EdgeS005G027082P01AtanUp : Rat := ((-51379359247 : Rat) / 1099511627776)
def q11EdgeS005G027082P01AtanIndex : Nat := 2
theorem q11EdgeS005G027082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G027082P01AtanArgument = q11EdgeS005G027082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS005G027082P01AtanArgument = N3.frac (-2001057804689789798257) (4517855603037500000000) := by simp only [q11EdgeS005G027082P01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (4517855603037500000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-2001057804689789798257 : Int) * 1 < (0 : Int) * 4517855603037500000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G027082P01AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G027082P01AtanArgument) = N3.frac (2001057804689789798257) (4517855603037500000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-2001057804689789798257) (4517855603037500000000))
  have hBridge8 : q11EdgeS005G027082P01AtanMagnitude = N3.frac (2001057804689789798257) (4517855603037500000000) := by simp only [q11EdgeS005G027082P01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (4517855603037500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (4517855603037500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (2001057804689789798257 : Int) * 4517855603037500000000 = (2001057804689789798257 : Int) * 4517855603037500000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G027082P01AtanArgument) = q11EdgeS005G027082P01AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G027082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS005G027082P01AtanMagnitude = q11EdgeS005G027082P01AtanReduced := by
  have hBridge1 : q11EdgeS005G027082P01AtanMagnitude = N3.frac (2001057804689789798257) (4517855603037500000000) := by simp only [q11EdgeS005G027082P01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (4517855603037500000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (2001057804689789798257 : Int) * 1 ≤ (1 : Int) * 4517855603037500000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G027082P01AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G027082P01AtanReduced = N3.frac (2001057804689789798257) (4517855603037500000000) := by simp only [q11EdgeS005G027082P01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (4517855603037500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4517855603037500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2001057804689789798257 : Int) * 4517855603037500000000 = (2001057804689789798257 : Int) * 4517855603037500000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G027082P01AtanMagnitude = q11EdgeS005G027082P01AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G027082P01AtanIndex_exact : atIdx q11EdgeS005G027082P01AtanReduced = q11EdgeS005G027082P01AtanIndex := by
  have hBridge1 : q11EdgeS005G027082P01AtanReduced = N3.frac (2001057804689789798257) (4517855603037500000000) := by simp only [q11EdgeS005G027082P01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (4517855603037500000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 4517855603037500000000 ≤ (2001057804689789798257 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G027082P01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (4517855603037500000000 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 4517855603037500000000 ≤ (2001057804689789798257 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G027082P01AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (4517855603037500000000 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (2001057804689789798257 : Int) * 8 < (5 : Int) * 4517855603037500000000 := by decide +kernel
  have hBridge37 : q11EdgeS005G027082P01AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G027082P01AtanIndex]
theorem q11EdgeS005G027082P01AtanRatio_exact : (q11EdgeS005G027082P01AtanReduced - (q11EdgeS005G027082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS005G027082P01AtanReduced * ((q11EdgeS005G027082P01AtanIndex : Rat) / 4)) = q11EdgeS005G027082P01AtanRatio := by
  have hBridge1 : q11EdgeS005G027082P01AtanReduced = N3.frac (2001057804689789798257) (4517855603037500000000) := by simp only [q11EdgeS005G027082P01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G027082P01AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G027082P01AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G027082P01AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G027082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (4517855603037500000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4517855603037500000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((2001057804689789798257 : Int) * 2 - (1 : Int) * 4517855603037500000000) * (4517855603037500000000 : Int) = (-257869996828960201743 : Int) * 4517855603037500000000 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G027082P01AtanReduced - ((q11EdgeS005G027082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (-257869996828960201743) (4517855603037500000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (4517855603037500000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (9035711206075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2001057804689789798257 : Int) * (1 : Int) * (9035711206075000000000 : Int) = (2001057804689789798257 : Int) * 4517855603037500000000 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G027082P01AtanReduced * ((q11EdgeS005G027082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (2001057804689789798257) (9035711206075000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (9035711206075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (9035711206075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 9035711206075000000000 + (2001057804689789798257 : Int) * 1) * (9035711206075000000000 : Int) = (11036769010764789798257 : Int) * 1 * 9035711206075000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G027082P01AtanReduced * ((q11EdgeS005G027082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (11036769010764789798257) (9035711206075000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (4517855603037500000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (9035711206075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11036769010764789798257 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11036769010764789798257 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-257869996828960201743 : Int) * 9035711206075000000000 * (11036769010764789798257 : Int) = (-515739993657920403486 : Int) * 4517855603037500000000 * (11036769010764789798257 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G027082P01AtanReduced - ((q11EdgeS005G027082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G027082P01AtanReduced * ((q11EdgeS005G027082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-515739993657920403486) (11036769010764789798257) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G027082P01AtanRatio = N3.frac (-515739993657920403486) (11036769010764789798257) := by simp only [q11EdgeS005G027082P01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (11036769010764789798257 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (11036769010764789798257 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-515739993657920403486 : Int) * 11036769010764789798257 = (-515739993657920403486 : Int) * 11036769010764789798257 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G027082P01AtanReduced - ((q11EdgeS005G027082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G027082P01AtanReduced * ((q11EdgeS005G027082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G027082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G027082P01AtanDown_exact : rdn q11EdgeS005G027082P01AtanRatio = q11EdgeS005G027082P01AtanDown := by
  have hBridge1 : q11EdgeS005G027082P01AtanRatio = N3.frac (-515739993657920403486) (11036769010764789798257) := by simp only [q11EdgeS005G027082P01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (11036769010764789798257 : Nat) := by decide +kernel
  have hInt3 : (-51379359248 : Int) * 11036769010764789798257 ≤ (-515739993657920403486 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-515739993657920403486 : Int) * 1099511627776 < ((-51379359248 : Int)+1) * 11036769010764789798257 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G027082P01AtanRatio) = N3.frac (-51379359248) 1099511627776 := root129_rdn_cert (-51379359248 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G027082P01AtanDown = N3.frac (-3211209953) (68719476736) := by simp only [q11EdgeS005G027082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-51379359248 : Int) * 68719476736 = (-3211209953 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G027082P01AtanRatio) = q11EdgeS005G027082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G027082P01AtanUp_exact : rup q11EdgeS005G027082P01AtanRatio = q11EdgeS005G027082P01AtanUp := by
  have hBridge1 : q11EdgeS005G027082P01AtanRatio = N3.frac (-515739993657920403486) (11036769010764789798257) := by simp only [q11EdgeS005G027082P01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (11036769010764789798257 : Nat) := by decide +kernel
  have hInt3 : ((-51379359247 : Int)-1) * 11036769010764789798257 < (-515739993657920403486 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-515739993657920403486 : Int) * 1099511627776 ≤ (-51379359247 : Int) * 11036769010764789798257 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G027082P01AtanRatio) = N3.frac (-51379359247) 1099511627776 := root129_rup_cert (-51379359247 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G027082P01AtanUp = N3.frac (-51379359247) (1099511627776) := by simp only [q11EdgeS005G027082P01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-51379359247 : Int) * 1099511627776 = (-51379359247 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G027082P01AtanRatio) = q11EdgeS005G027082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G027082P01AtanH0 : Rat := ((1161683510562653895372614789237499908249018620391362737188765830544162439402615770571874257626097885645293468179 : Rat) / (495 * 2 ^ 360))
def q11EdgeS005G027082P01AtanH1 : Rat := ((81950990718279330415947545305476317632308959470144299643581070369076097499899244514626349 : Rat) / (495 * 2 ^ 288))
def q11EdgeS005G027082P01AtanH2 : Rat := ((10409682819341173515968882135109635088145977641418746663040340778899 : Rat) / (495 * 2 ^ 216))
def q11EdgeS005G027082P01AtanH3 : Rat := ((2204030848916061400880015654631258583571207359 : Rat) / (693 * 2 ^ 144))
def q11EdgeS005G027082P01AtanH4 : Rat := ((51853224487305880990775 : Rat) / (99 * 2 ^ 72))
def q11EdgeS005G027082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G027082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G027082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G027082P01AtanP1 : Rat := ((10311869362246262209 : Rat) / (1 * 2 ^ 72))
def q11EdgeS005G027082P01AtanP2 : Rat := ((106334649744033134500071726391581559681 : Rat) / (1 * 2 ^ 144))
def q11EdgeS005G027082P01AtanP3 : Rat := ((1096509016840682627703321706450978473998312867412708395329 : Rat) / (1 * 2 ^ 216))
def q11EdgeS005G027082P01AtanP4 : Rat := ((11307057736186205956455140235347547281012983606381749500235476694204564821761 : Rat) / (1 * 2 ^ 288))
def q11EdgeS005G027082P01AtanP5 : Rat := ((116596902246928116944795421034459442872685656851010431448025380037645729456943080417372555130049 : Rat) / (1 * 2 ^ 360))
def q11EdgeS005G027082P01AtanP6 : Rat := ((1202332024012920418449274529066168326627467539061516742410040024539039202973327389629289397156055016061038149018241 : Rat) / (1 * 2 ^ 432))
theorem q11EdgeS005G027082P01AtanH6_exact : hsum (-q11EdgeS005G027082P01AtanDown ^ 2) 6 0 = q11EdgeS005G027082P01AtanH6 := by
  have hBridge1 : q11EdgeS005G027082P01AtanDown = N3.frac (-3211209953) (68719476736) := by simp only [q11EdgeS005G027082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3211209953 : Int) * (-3211209953 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (10311869362246262209 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS005G027082P01AtanDown * q11EdgeS005G027082P01AtanDown) = N3.frac (10311869362246262209) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082P01AtanDown ^ 2) = (q11EdgeS005G027082P01AtanDown * q11EdgeS005G027082P01AtanDown) := pow_two q11EdgeS005G027082P01AtanDown
  have hBridge8 : (q11EdgeS005G027082P01AtanDown ^ 2) = N3.frac (10311869362246262209) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G027082P01AtanDown ^ 2)) = N3.frac (-10311869362246262209) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10311869362246262209) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G027082P01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G027082P01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G027082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G027082P01AtanH5_exact : hsum (-q11EdgeS005G027082P01AtanDown ^ 2) 5 1 = q11EdgeS005G027082P01AtanH5 := by
  have hBridge1 : q11EdgeS005G027082P01AtanDown = N3.frac (-3211209953) (68719476736) := by simp only [q11EdgeS005G027082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3211209953 : Int) * (-3211209953 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (10311869362246262209 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS005G027082P01AtanDown * q11EdgeS005G027082P01AtanDown) = N3.frac (10311869362246262209) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082P01AtanDown ^ 2) = (q11EdgeS005G027082P01AtanDown * q11EdgeS005G027082P01AtanDown) := pow_two q11EdgeS005G027082P01AtanDown
  have hBridge8 : (q11EdgeS005G027082P01AtanDown ^ 2) = N3.frac (10311869362246262209) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G027082P01AtanDown ^ 2)) = N3.frac (-10311869362246262209) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10311869362246262209) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G027082P01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G027082P01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G027082P01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G027082P01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-10311869362246262209 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G027082P01AtanDown ^ 2)) * q11EdgeS005G027082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G027082P01AtanDown ^ 2)) * q11EdgeS005G027082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G027082P01AtanDown ^ 2)) * q11EdgeS005G027082P01AtanH6)) = q11EdgeS005G027082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G027082P01AtanDown ^ 2) 5 0 q11EdgeS005G027082P01AtanH6 q11EdgeS005G027082P01AtanH5 q11EdgeS005G027082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_a151060975b30617 : q11EdgeS005G027082P01AtanH4 = N3.frac (51853224487305880990775) (((99 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS005G027082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082P01AtanH4_exact : hsum (-q11EdgeS005G027082P01AtanDown ^ 2) 4 2 = q11EdgeS005G027082P01AtanH4 := by
  have hBridge1 : q11EdgeS005G027082P01AtanDown = N3.frac (-3211209953) (68719476736) := by simp only [q11EdgeS005G027082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3211209953 : Int) * (-3211209953 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (10311869362246262209 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS005G027082P01AtanDown * q11EdgeS005G027082P01AtanDown) = N3.frac (10311869362246262209) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082P01AtanDown ^ 2) = (q11EdgeS005G027082P01AtanDown * q11EdgeS005G027082P01AtanDown) := pow_two q11EdgeS005G027082P01AtanDown
  have hBridge8 : (q11EdgeS005G027082P01AtanDown ^ 2) = N3.frac (10311869362246262209) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G027082P01AtanDown ^ 2)) = N3.frac (-10311869362246262209) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10311869362246262209) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G027082P01AtanH4 = N3.frac (51853224487305880990775) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_a151060975b30617
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G027082P01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G027082P01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-10311869362246262209 : Int) * (1 : Int) * (((11 * 2 ^ 72 : Nat) : Int) : Int) = (-10311869362246262209 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G027082P01AtanDown ^ 2)) * q11EdgeS005G027082P01AtanH5) = N3.frac (-10311869362246262209) (((11 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 72 : Nat) : Int) + (-10311869362246262209 : Int) * 9) * (((99 * 2 ^ 72 : Nat) : Int) : Int) = (51853224487305880990775 : Int) * 9 * ((11 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G027082P01AtanDown ^ 2)) * q11EdgeS005G027082P01AtanH5)) = N3.frac (51853224487305880990775) (((99 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (51853224487305880990775 : Int) * ((99 * 2 ^ 72 : Nat) : Int) = (51853224487305880990775 : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G027082P01AtanDown ^ 2)) * q11EdgeS005G027082P01AtanH5)) = q11EdgeS005G027082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G027082P01AtanDown ^ 2) 4 1 q11EdgeS005G027082P01AtanH5 q11EdgeS005G027082P01AtanH4 q11EdgeS005G027082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_4312dd5aed8d50bf : q11EdgeS005G027082P01AtanH3 = N3.frac (2204030848916061400880015654631258583571207359) (((693 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS005G027082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082P01AtanH3_exact : hsum (-q11EdgeS005G027082P01AtanDown ^ 2) 3 3 = q11EdgeS005G027082P01AtanH3 := by
  have hBridge1 : q11EdgeS005G027082P01AtanDown = N3.frac (-3211209953) (68719476736) := by simp only [q11EdgeS005G027082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3211209953 : Int) * (-3211209953 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (10311869362246262209 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS005G027082P01AtanDown * q11EdgeS005G027082P01AtanDown) = N3.frac (10311869362246262209) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082P01AtanDown ^ 2) = (q11EdgeS005G027082P01AtanDown * q11EdgeS005G027082P01AtanDown) := pow_two q11EdgeS005G027082P01AtanDown
  have hBridge8 : (q11EdgeS005G027082P01AtanDown ^ 2) = N3.frac (10311869362246262209) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G027082P01AtanDown ^ 2)) = N3.frac (-10311869362246262209) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10311869362246262209) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G027082P01AtanH3 = N3.frac (2204030848916061400880015654631258583571207359) (((693 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_4312dd5aed8d50bf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G027082P01AtanH4 = N3.frac (51853224487305880990775) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_a151060975b30617
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-10311869362246262209 : Int) * (51853224487305880990775 : Int) * (((99 * 2 ^ 144 : Nat) : Int) : Int) = (-534703676924327161717207765847029360121975 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G027082P01AtanDown ^ 2)) * q11EdgeS005G027082P01AtanH4) = N3.frac (-534703676924327161717207765847029360121975) (((99 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 144 : Nat) : Int) + (-534703676924327161717207765847029360121975 : Int) * 7) * (((693 * 2 ^ 144 : Nat) : Int) : Int) = (2204030848916061400880015654631258583571207359 : Int) * 7 * ((99 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G027082P01AtanDown ^ 2)) * q11EdgeS005G027082P01AtanH4)) = N3.frac (2204030848916061400880015654631258583571207359) (((693 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (2204030848916061400880015654631258583571207359 : Int) * ((693 * 2 ^ 144 : Nat) : Int) = (2204030848916061400880015654631258583571207359 : Int) * ((693 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G027082P01AtanDown ^ 2)) * q11EdgeS005G027082P01AtanH4)) = q11EdgeS005G027082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G027082P01AtanDown ^ 2) 3 2 q11EdgeS005G027082P01AtanH4 q11EdgeS005G027082P01AtanH3 q11EdgeS005G027082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_8c2c59a938a82382 : q11EdgeS005G027082P01AtanH2 = N3.frac (10409682819341173515968882135109635088145977641418746663040340778899) (((495 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS005G027082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082P01AtanH2_exact : hsum (-q11EdgeS005G027082P01AtanDown ^ 2) 2 4 = q11EdgeS005G027082P01AtanH2 := by
  have hBridge1 : q11EdgeS005G027082P01AtanDown = N3.frac (-3211209953) (68719476736) := by simp only [q11EdgeS005G027082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3211209953 : Int) * (-3211209953 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (10311869362246262209 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS005G027082P01AtanDown * q11EdgeS005G027082P01AtanDown) = N3.frac (10311869362246262209) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082P01AtanDown ^ 2) = (q11EdgeS005G027082P01AtanDown * q11EdgeS005G027082P01AtanDown) := pow_two q11EdgeS005G027082P01AtanDown
  have hBridge8 : (q11EdgeS005G027082P01AtanDown ^ 2) = N3.frac (10311869362246262209) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G027082P01AtanDown ^ 2)) = N3.frac (-10311869362246262209) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10311869362246262209) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G027082P01AtanH2 = N3.frac (10409682819341173515968882135109635088145977641418746663040340778899) (((495 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_8c2c59a938a82382
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G027082P01AtanH3 = N3.frac (2204030848916061400880015654631258583571207359) (((693 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_4312dd5aed8d50bf
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-10311869362246262209 : Int) * (2204030848916061400880015654631258583571207359 : Int) * (((99 * 2 ^ 216 : Nat) : Int) : Int) = (-3246811169197593425000521114747542284927360647123070227289199433 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((693 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G027082P01AtanDown ^ 2)) * q11EdgeS005G027082P01AtanH3) = N3.frac (-3246811169197593425000521114747542284927360647123070227289199433) (((99 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 216 : Nat) : Int) + (-3246811169197593425000521114747542284927360647123070227289199433 : Int) * 5) * (((495 * 2 ^ 216 : Nat) : Int) : Int) = (10409682819341173515968882135109635088145977641418746663040340778899 : Int) * 5 * ((99 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G027082P01AtanDown ^ 2)) * q11EdgeS005G027082P01AtanH3)) = N3.frac (10409682819341173515968882135109635088145977641418746663040340778899) (((495 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (10409682819341173515968882135109635088145977641418746663040340778899 : Int) * ((495 * 2 ^ 216 : Nat) : Int) = (10409682819341173515968882135109635088145977641418746663040340778899 : Int) * ((495 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G027082P01AtanDown ^ 2)) * q11EdgeS005G027082P01AtanH3)) = q11EdgeS005G027082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G027082P01AtanDown ^ 2) 2 3 q11EdgeS005G027082P01AtanH3 q11EdgeS005G027082P01AtanH2 q11EdgeS005G027082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_58aabeb739e03ef4 : q11EdgeS005G027082P01AtanH1 = N3.frac (81950990718279330415947545305476317632308959470144299643581070369076097499899244514626349) (((495 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS005G027082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082P01AtanH1_exact : hsum (-q11EdgeS005G027082P01AtanDown ^ 2) 1 5 = q11EdgeS005G027082P01AtanH1 := by
  have hBridge1 : q11EdgeS005G027082P01AtanDown = N3.frac (-3211209953) (68719476736) := by simp only [q11EdgeS005G027082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3211209953 : Int) * (-3211209953 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (10311869362246262209 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS005G027082P01AtanDown * q11EdgeS005G027082P01AtanDown) = N3.frac (10311869362246262209) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082P01AtanDown ^ 2) = (q11EdgeS005G027082P01AtanDown * q11EdgeS005G027082P01AtanDown) := pow_two q11EdgeS005G027082P01AtanDown
  have hBridge8 : (q11EdgeS005G027082P01AtanDown ^ 2) = N3.frac (10311869362246262209) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G027082P01AtanDown ^ 2)) = N3.frac (-10311869362246262209) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10311869362246262209) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G027082P01AtanH1 = N3.frac (81950990718279330415947545305476317632308959470144299643581070369076097499899244514626349) (((495 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_58aabeb739e03ef4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G027082P01AtanH2 = N3.frac (10409682819341173515968882135109635088145977641418746663040340778899) (((495 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_8c2c59a938a82382
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-10311869362246262209 : Int) * (10409682819341173515968882135109635088145977641418746663040340778899 : Int) * (((495 * 2 ^ 288 : Nat) : Int) : Int) = (-107343289335465539690525638749120984266305411418073734095485818295219507168762448327891 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((495 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G027082P01AtanDown ^ 2)) * q11EdgeS005G027082P01AtanH2) = N3.frac (-107343289335465539690525638749120984266305411418073734095485818295219507168762448327891) (((495 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((495 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 288 : Nat) : Int) + (-107343289335465539690525638749120984266305411418073734095485818295219507168762448327891 : Int) * 3) * (((495 * 2 ^ 288 : Nat) : Int) : Int) = (81950990718279330415947545305476317632308959470144299643581070369076097499899244514626349 : Int) * 3 * ((495 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G027082P01AtanDown ^ 2)) * q11EdgeS005G027082P01AtanH2)) = N3.frac (81950990718279330415947545305476317632308959470144299643581070369076097499899244514626349) (((495 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (81950990718279330415947545305476317632308959470144299643581070369076097499899244514626349 : Int) * ((495 * 2 ^ 288 : Nat) : Int) = (81950990718279330415947545305476317632308959470144299643581070369076097499899244514626349 : Int) * ((495 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G027082P01AtanDown ^ 2)) * q11EdgeS005G027082P01AtanH2)) = q11EdgeS005G027082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G027082P01AtanDown ^ 2) 1 4 q11EdgeS005G027082P01AtanH2 q11EdgeS005G027082P01AtanH1 q11EdgeS005G027082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_4bcc22a2aa4eab39 : q11EdgeS005G027082P01AtanH0 = N3.frac (1161683510562653895372614789237499908249018620391362737188765830544162439402615770571874257626097885645293468179) (((495 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS005G027082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082P01AtanH0_exact : hsum (-q11EdgeS005G027082P01AtanDown ^ 2) 0 6 = q11EdgeS005G027082P01AtanH0 := by
  have hBridge1 : q11EdgeS005G027082P01AtanDown = N3.frac (-3211209953) (68719476736) := by simp only [q11EdgeS005G027082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3211209953 : Int) * (-3211209953 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (10311869362246262209 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS005G027082P01AtanDown * q11EdgeS005G027082P01AtanDown) = N3.frac (10311869362246262209) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082P01AtanDown ^ 2) = (q11EdgeS005G027082P01AtanDown * q11EdgeS005G027082P01AtanDown) := pow_two q11EdgeS005G027082P01AtanDown
  have hBridge8 : (q11EdgeS005G027082P01AtanDown ^ 2) = N3.frac (10311869362246262209) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G027082P01AtanDown ^ 2)) = N3.frac (-10311869362246262209) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10311869362246262209) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G027082P01AtanH0 = N3.frac (1161683510562653895372614789237499908249018620391362737188765830544162439402615770571874257626097885645293468179) (((495 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_4bcc22a2aa4eab39
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G027082P01AtanH1 = N3.frac (81950990718279330415947545305476317632308959470144299643581070369076097499899244514626349) (((495 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_58aabeb739e03ef4
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-10311869362246262209 : Int) * (81950990718279330415947545305476317632308959470144299643581070369076097499899244514626349 : Int) * (((495 * 2 ^ 360 : Nat) : Int) : Int) = (-845067910393552432678106173221920301944241318255598811343200364281028029115408942656746574362622355514344941 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((495 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G027082P01AtanDown ^ 2)) * q11EdgeS005G027082P01AtanH1) = N3.frac (-845067910393552432678106173221920301944241318255598811343200364281028029115408942656746574362622355514344941) (((495 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((495 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 360 : Nat) : Int) + (-845067910393552432678106173221920301944241318255598811343200364281028029115408942656746574362622355514344941 : Int) * 1) * (((495 * 2 ^ 360 : Nat) : Int) : Int) = (1161683510562653895372614789237499908249018620391362737188765830544162439402615770571874257626097885645293468179 : Int) * 1 * ((495 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G027082P01AtanDown ^ 2)) * q11EdgeS005G027082P01AtanH1)) = N3.frac (1161683510562653895372614789237499908249018620391362737188765830544162439402615770571874257626097885645293468179) (((495 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1161683510562653895372614789237499908249018620391362737188765830544162439402615770571874257626097885645293468179 : Int) * ((495 * 2 ^ 360 : Nat) : Int) = (1161683510562653895372614789237499908249018620391362737188765830544162439402615770571874257626097885645293468179 : Int) * ((495 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G027082P01AtanDown ^ 2)) * q11EdgeS005G027082P01AtanH1)) = q11EdgeS005G027082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G027082P01AtanDown ^ 2) 0 5 q11EdgeS005G027082P01AtanH1 q11EdgeS005G027082P01AtanH0 q11EdgeS005G027082P01AtanH1_exact hBridge33
theorem q11EdgeS005G027082P01AtanP0_exact : (q11EdgeS005G027082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G027082P01AtanP0 := by
  have hBridge1 : q11EdgeS005G027082P01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G027082P01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G027082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_3cf2e2f1ef10b04d : q11EdgeS005G027082P01AtanP1 = N3.frac (10311869362246262209) (((1 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS005G027082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082P01AtanP1_exact : (q11EdgeS005G027082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G027082P01AtanP1 := by
  have hBridge1 : q11EdgeS005G027082P01AtanP1 = N3.frac (10311869362246262209) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_3cf2e2f1ef10b04d
  have hBridge2 : q11EdgeS005G027082P01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G027082P01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G027082P01AtanDown = N3.frac (-3211209953) (68719476736) := by simp only [q11EdgeS005G027082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3211209953 : Int) * (-3211209953 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (10311869362246262209 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS005G027082P01AtanDown * q11EdgeS005G027082P01AtanDown) = N3.frac (10311869362246262209) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082P01AtanDown ^ 2) = (q11EdgeS005G027082P01AtanDown * q11EdgeS005G027082P01AtanDown) := pow_two q11EdgeS005G027082P01AtanDown
  have hBridge10 : (q11EdgeS005G027082P01AtanDown ^ 2) = N3.frac (10311869362246262209) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (10311869362246262209 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (10311869362246262209 : Int) * 1 * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G027082P01AtanP0 * (q11EdgeS005G027082P01AtanDown ^ 2)) = N3.frac (10311869362246262209) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10311869362246262209 : Int) * ((1 * 2 ^ 72 : Nat) : Int) = (10311869362246262209 : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G027082P01AtanP0 * (q11EdgeS005G027082P01AtanDown ^ 2)) = q11EdgeS005G027082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082P01AtanDown ^ 2) 0 q11EdgeS005G027082P01AtanP0 q11EdgeS005G027082P01AtanP1 q11EdgeS005G027082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_9ec0bd562ae64f74 : q11EdgeS005G027082P01AtanP2 = N3.frac (106334649744033134500071726391581559681) (((1 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS005G027082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082P01AtanP2_exact : (q11EdgeS005G027082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G027082P01AtanP2 := by
  have hBridge1 : q11EdgeS005G027082P01AtanP2 = N3.frac (106334649744033134500071726391581559681) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_9ec0bd562ae64f74
  have hBridge2 : q11EdgeS005G027082P01AtanP1 = N3.frac (10311869362246262209) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_3cf2e2f1ef10b04d
  have hBridge3 : q11EdgeS005G027082P01AtanDown = N3.frac (-3211209953) (68719476736) := by simp only [q11EdgeS005G027082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3211209953 : Int) * (-3211209953 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (10311869362246262209 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS005G027082P01AtanDown * q11EdgeS005G027082P01AtanDown) = N3.frac (10311869362246262209) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082P01AtanDown ^ 2) = (q11EdgeS005G027082P01AtanDown * q11EdgeS005G027082P01AtanDown) := pow_two q11EdgeS005G027082P01AtanDown
  have hBridge10 : (q11EdgeS005G027082P01AtanDown ^ 2) = N3.frac (10311869362246262209) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10311869362246262209 : Int) * (10311869362246262209 : Int) * (((1 * 2 ^ 144 : Nat) : Int) : Int) = (106334649744033134500071726391581559681 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G027082P01AtanP1 * (q11EdgeS005G027082P01AtanDown ^ 2)) = N3.frac (106334649744033134500071726391581559681) (((1 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (106334649744033134500071726391581559681 : Int) * ((1 * 2 ^ 144 : Nat) : Int) = (106334649744033134500071726391581559681 : Int) * ((1 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G027082P01AtanP1 * (q11EdgeS005G027082P01AtanDown ^ 2)) = q11EdgeS005G027082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082P01AtanDown ^ 2) 1 q11EdgeS005G027082P01AtanP1 q11EdgeS005G027082P01AtanP2 q11EdgeS005G027082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_834fa26fb63e1ed8 : q11EdgeS005G027082P01AtanP3 = N3.frac (1096509016840682627703321706450978473998312867412708395329) (((1 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS005G027082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082P01AtanP3_exact : (q11EdgeS005G027082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G027082P01AtanP3 := by
  have hBridge1 : q11EdgeS005G027082P01AtanP3 = N3.frac (1096509016840682627703321706450978473998312867412708395329) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_834fa26fb63e1ed8
  have hBridge2 : q11EdgeS005G027082P01AtanP2 = N3.frac (106334649744033134500071726391581559681) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_9ec0bd562ae64f74
  have hBridge3 : q11EdgeS005G027082P01AtanDown = N3.frac (-3211209953) (68719476736) := by simp only [q11EdgeS005G027082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3211209953 : Int) * (-3211209953 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (10311869362246262209 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS005G027082P01AtanDown * q11EdgeS005G027082P01AtanDown) = N3.frac (10311869362246262209) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082P01AtanDown ^ 2) = (q11EdgeS005G027082P01AtanDown * q11EdgeS005G027082P01AtanDown) := pow_two q11EdgeS005G027082P01AtanDown
  have hBridge10 : (q11EdgeS005G027082P01AtanDown ^ 2) = N3.frac (10311869362246262209) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (106334649744033134500071726391581559681 : Int) * (10311869362246262209 : Int) * (((1 * 2 ^ 216 : Nat) : Int) : Int) = (1096509016840682627703321706450978473998312867412708395329 : Int) * ((1 * 2 ^ 144 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G027082P01AtanP2 * (q11EdgeS005G027082P01AtanDown ^ 2)) = N3.frac (1096509016840682627703321706450978473998312867412708395329) (((1 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1096509016840682627703321706450978473998312867412708395329 : Int) * ((1 * 2 ^ 216 : Nat) : Int) = (1096509016840682627703321706450978473998312867412708395329 : Int) * ((1 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G027082P01AtanP2 * (q11EdgeS005G027082P01AtanDown ^ 2)) = q11EdgeS005G027082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082P01AtanDown ^ 2) 2 q11EdgeS005G027082P01AtanP2 q11EdgeS005G027082P01AtanP3 q11EdgeS005G027082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c5bd40fb19707fdd : q11EdgeS005G027082P01AtanP4 = N3.frac (11307057736186205956455140235347547281012983606381749500235476694204564821761) (((1 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS005G027082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082P01AtanP4_exact : (q11EdgeS005G027082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G027082P01AtanP4 := by
  have hBridge1 : q11EdgeS005G027082P01AtanP4 = N3.frac (11307057736186205956455140235347547281012983606381749500235476694204564821761) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_c5bd40fb19707fdd
  have hBridge2 : q11EdgeS005G027082P01AtanP3 = N3.frac (1096509016840682627703321706450978473998312867412708395329) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_834fa26fb63e1ed8
  have hBridge3 : q11EdgeS005G027082P01AtanDown = N3.frac (-3211209953) (68719476736) := by simp only [q11EdgeS005G027082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3211209953 : Int) * (-3211209953 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (10311869362246262209 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS005G027082P01AtanDown * q11EdgeS005G027082P01AtanDown) = N3.frac (10311869362246262209) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082P01AtanDown ^ 2) = (q11EdgeS005G027082P01AtanDown * q11EdgeS005G027082P01AtanDown) := pow_two q11EdgeS005G027082P01AtanDown
  have hBridge10 : (q11EdgeS005G027082P01AtanDown ^ 2) = N3.frac (10311869362246262209) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1096509016840682627703321706450978473998312867412708395329 : Int) * (10311869362246262209 : Int) * (((1 * 2 ^ 288 : Nat) : Int) : Int) = (11307057736186205956455140235347547281012983606381749500235476694204564821761 : Int) * ((1 * 2 ^ 216 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G027082P01AtanP3 * (q11EdgeS005G027082P01AtanDown ^ 2)) = N3.frac (11307057736186205956455140235347547281012983606381749500235476694204564821761) (((1 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11307057736186205956455140235347547281012983606381749500235476694204564821761 : Int) * ((1 * 2 ^ 288 : Nat) : Int) = (11307057736186205956455140235347547281012983606381749500235476694204564821761 : Int) * ((1 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G027082P01AtanP3 * (q11EdgeS005G027082P01AtanDown ^ 2)) = q11EdgeS005G027082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082P01AtanDown ^ 2) 3 q11EdgeS005G027082P01AtanP3 q11EdgeS005G027082P01AtanP4 q11EdgeS005G027082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_75714c48b8201cdc : q11EdgeS005G027082P01AtanP5 = N3.frac (116596902246928116944795421034459442872685656851010431448025380037645729456943080417372555130049) (((1 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS005G027082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082P01AtanP5_exact : (q11EdgeS005G027082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G027082P01AtanP5 := by
  have hBridge1 : q11EdgeS005G027082P01AtanP5 = N3.frac (116596902246928116944795421034459442872685656851010431448025380037645729456943080417372555130049) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_75714c48b8201cdc
  have hBridge2 : q11EdgeS005G027082P01AtanP4 = N3.frac (11307057736186205956455140235347547281012983606381749500235476694204564821761) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_c5bd40fb19707fdd
  have hBridge3 : q11EdgeS005G027082P01AtanDown = N3.frac (-3211209953) (68719476736) := by simp only [q11EdgeS005G027082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3211209953 : Int) * (-3211209953 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (10311869362246262209 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS005G027082P01AtanDown * q11EdgeS005G027082P01AtanDown) = N3.frac (10311869362246262209) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082P01AtanDown ^ 2) = (q11EdgeS005G027082P01AtanDown * q11EdgeS005G027082P01AtanDown) := pow_two q11EdgeS005G027082P01AtanDown
  have hBridge10 : (q11EdgeS005G027082P01AtanDown ^ 2) = N3.frac (10311869362246262209) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11307057736186205956455140235347547281012983606381749500235476694204564821761 : Int) * (10311869362246262209 : Int) * (((1 * 2 ^ 360 : Nat) : Int) : Int) = (116596902246928116944795421034459442872685656851010431448025380037645729456943080417372555130049 : Int) * ((1 * 2 ^ 288 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G027082P01AtanP4 * (q11EdgeS005G027082P01AtanDown ^ 2)) = N3.frac (116596902246928116944795421034459442872685656851010431448025380037645729456943080417372555130049) (((1 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (116596902246928116944795421034459442872685656851010431448025380037645729456943080417372555130049 : Int) * ((1 * 2 ^ 360 : Nat) : Int) = (116596902246928116944795421034459442872685656851010431448025380037645729456943080417372555130049 : Int) * ((1 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G027082P01AtanP4 * (q11EdgeS005G027082P01AtanDown ^ 2)) = q11EdgeS005G027082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082P01AtanDown ^ 2) 4 q11EdgeS005G027082P01AtanP4 q11EdgeS005G027082P01AtanP5 q11EdgeS005G027082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_19d91a50961f37cf : q11EdgeS005G027082P01AtanP6 = N3.frac (1202332024012920418449274529066168326627467539061516742410040024539039202973327389629289397156055016061038149018241) (((1 * 2 ^ 432 : Nat) : Int)) := by simp only [q11EdgeS005G027082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082P01AtanP6_exact : (q11EdgeS005G027082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G027082P01AtanP6 := by
  have hBridge1 : q11EdgeS005G027082P01AtanP6 = N3.frac (1202332024012920418449274529066168326627467539061516742410040024539039202973327389629289397156055016061038149018241) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_19d91a50961f37cf
  have hBridge2 : q11EdgeS005G027082P01AtanP5 = N3.frac (116596902246928116944795421034459442872685656851010431448025380037645729456943080417372555130049) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_75714c48b8201cdc
  have hBridge3 : q11EdgeS005G027082P01AtanDown = N3.frac (-3211209953) (68719476736) := by simp only [q11EdgeS005G027082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3211209953 : Int) * (-3211209953 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (10311869362246262209 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS005G027082P01AtanDown * q11EdgeS005G027082P01AtanDown) = N3.frac (10311869362246262209) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082P01AtanDown ^ 2) = (q11EdgeS005G027082P01AtanDown * q11EdgeS005G027082P01AtanDown) := pow_two q11EdgeS005G027082P01AtanDown
  have hBridge10 : (q11EdgeS005G027082P01AtanDown ^ 2) = N3.frac (10311869362246262209) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (116596902246928116944795421034459442872685656851010431448025380037645729456943080417372555130049 : Int) * (10311869362246262209 : Int) * (((1 * 2 ^ 432 : Nat) : Int) : Int) = (1202332024012920418449274529066168326627467539061516742410040024539039202973327389629289397156055016061038149018241 : Int) * ((1 * 2 ^ 360 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G027082P01AtanP5 * (q11EdgeS005G027082P01AtanDown ^ 2)) = N3.frac (1202332024012920418449274529066168326627467539061516742410040024539039202973327389629289397156055016061038149018241) (((1 * 2 ^ 432 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1202332024012920418449274529066168326627467539061516742410040024539039202973327389629289397156055016061038149018241 : Int) * ((1 * 2 ^ 432 : Nat) : Int) = (1202332024012920418449274529066168326627467539061516742410040024539039202973327389629289397156055016061038149018241 : Int) * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G027082P01AtanP5 * (q11EdgeS005G027082P01AtanDown ^ 2)) = q11EdgeS005G027082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082P01AtanDown ^ 2) 5 q11EdgeS005G027082P01AtanP5 q11EdgeS005G027082P01AtanP6 q11EdgeS005G027082P01AtanP5_exact hBridge19
def q11EdgeS005G027082P01AtanSeries : QI := ⟨((-229012699564105958032213096535036534918791997248663458858712961083548164184959300785237335604955304740155714325997369889860532755006912335367311 : Rat) / (6435 * 2 ^ 468)), ((-229012699559645421839465078931973963262028969907759239934618218395671401081420372167459378995204999880303418239488367606353620715155099183821681 : Rat) / (6435 * 2 ^ 468))⟩
def q11EdgeS005G027082P01AtanShifted : QI := ⟨((195017240113022850936277044434387234490273287714310725700191196069421928740125891662482795113445619334574933108485956516847028601760710511699248249047398829729 : Rat) / (613689422607421875 * 2 ^ 468)), ((39003448022689648163437439084219502298492528249117053516833405828804250837623635319926005458282390095461510923536971571571279348853919072736893195556172315923 : Rat) / (122737884521484375 * 2 ^ 468))⟩
def q11EdgeS005G027082P01AtanPositive : QI := ⟨((195017240113022850936277044434387234490273287714310725700191196069421928740125891662482795113445619334574933108485956516847028601760710511699248249047398829729 : Rat) / (613689422607421875 * 2 ^ 468)), ((39003448022689648163437439084219502298492528249117053516833405828804250837623635319926005458282390095461510923536971571571279348853919072736893195556172315923 : Rat) / (122737884521484375 * 2 ^ 468))⟩
def q11EdgeS005G027082P01AtanValue : QI := ⟨((-458443926841 : Rat) / 1099511627776), ((-458443926839 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_dc337027af0d7155 : q11EdgeS005G027082P01AtanSeries.lo = N3.frac (-229012699564105958032213096535036534918791997248663458858712961083548164184959300785237335604955304740155714325997369889860532755006912335367311) (((6435 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G027082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8c4292cd0a429bad : q11EdgeS005G027082P01AtanSeries.hi = N3.frac (-229012699559645421839465078931973963262028969907759239934618218395671401081420372167459378995204999880303418239488367606353620715155099183821681) (((6435 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G027082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082P01AtanSeries_exact : atser q11EdgeS005G027082P01AtanRatio = q11EdgeS005G027082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G027082P01AtanRatio q11EdgeS005G027082P01AtanDown q11EdgeS005G027082P01AtanUp q11EdgeS005G027082P01AtanH0 q11EdgeS005G027082P01AtanP6 q11EdgeS005G027082P01AtanSeries
    q11EdgeS005G027082P01AtanDown_exact q11EdgeS005G027082P01AtanUp_exact q11EdgeS005G027082P01AtanH0_exact q11EdgeS005G027082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G027082P01AtanDown = N3.frac (-3211209953) (68719476736) := by simp only [q11EdgeS005G027082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G027082P01AtanUp = N3.frac (-51379359247) (1099511627776) := by simp only [q11EdgeS005G027082P01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G027082P01AtanH0 = N3.frac (1161683510562653895372614789237499908249018620391362737188765830544162439402615770571874257626097885645293468179) (((495 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_4bcc22a2aa4eab39
  have hBridge7 : q11EdgeS005G027082P01AtanP6 = N3.frac (1202332024012920418449274529066168326627467539061516742410040024539039202973327389629289397156055016061038149018241) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_19d91a50961f37cf
  have hInt8 : 0 < (68719476736 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-3211209953 : Int) * 1 < (0 : Int) * 68719476736 := by decide +kernel
  have hBridge11 : q11EdgeS005G027082P01AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((495 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (-3211209953 : Int) * (1161683510562653895372614789237499908249018620391362737188765830544162439402615770571874257626097885645293468179 : Int) * (((495 * 2 ^ 396 : Nat) : Int) : Int) = (-3730409651354774818914761254834456986205835396283072776893888074829725831458439136695167117953411682936422212622293585587 : Int) * 68719476736 * ((495 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G027082P01AtanDown * q11EdgeS005G027082P01AtanH0) = N3.frac (-3730409651354774818914761254834456986205835396283072776893888074829725831458439136695167117953411682936422212622293585587) (((495 * 2 ^ 396 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G027082P01AtanDown) = N3.frac (3211209953) (68719476736) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-3211209953) (68719476736))
  have hInt18 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (3211209953 : Int) * (1202332024012920418449274529066168326627467539061516742410040024539039202973327389629289397156055016061038149018241 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (3860940562320925048321235193366667526039478684618758842503257733928126925645136107105083092464893761790780559640072677752673 : Int) * 68719476736 * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G027082P01AtanDown) * q11EdgeS005G027082P01AtanP6) = N3.frac (3860940562320925048321235193366667526039478684618758842503257733928126925645136107105083092464893761790780559640072677752673) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (3860940562320925048321235193366667526039478684618758842503257733928126925645136107105083092464893761790780559640072677752673 : Int) * 1 * (((13 * 2 ^ 468 : Nat) : Int) : Int) = (3860940562320925048321235193366667526039478684618758842503257733928126925645136107105083092464893761790780559640072677752673 : Int) * ((1 * 2 ^ 468 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G027082P01AtanDown) * q11EdgeS005G027082P01AtanP6) / (13 : Rat)) = N3.frac (3860940562320925048321235193366667526039478684618758842503257733928126925645136107105083092464893761790780559640072677752673) (((13 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((495 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((6435 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt33 : ((-3730409651354774818914761254834456986205835396283072776893888074829725831458439136695167117953411682936422212622293585587 : Int) * ((13 * 2 ^ 468 : Nat) : Int) - (3860940562320925048321235193366667526039478684618758842503257733928126925645136107105083092464893761790780559640072677752673 : Int) * ((495 * 2 ^ 396 : Nat) : Int)) * (((6435 * 2 ^ 468 : Nat) : Int) : Int) = (-229012699564105958032213096535036534918791997248663458858712961083548164184959300785237335604955304740155714325997369889860532755006912335367311 : Int) * ((495 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G027082P01AtanDown * q11EdgeS005G027082P01AtanH0) - (((-q11EdgeS005G027082P01AtanDown) * q11EdgeS005G027082P01AtanP6) / (13 : Rat))) = N3.frac (-229012699564105958032213096535036534918791997248663458858712961083548164184959300785237335604955304740155714325997369889860532755006912335367311) (((6435 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((495 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt36 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((6435 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt38 : ((-3730409651354774818914761254834456986205835396283072776893888074829725831458439136695167117953411682936422212622293585587 : Int) * ((13 * 2 ^ 468 : Nat) : Int) + (3860940562320925048321235193366667526039478684618758842503257733928126925645136107105083092464893761790780559640072677752673 : Int) * ((495 * 2 ^ 396 : Nat) : Int)) * (((6435 * 2 ^ 468 : Nat) : Int) : Int) = (-229012699564105954209881939837320737080769155815662608079629063310976910106734144196391679216270558706123452785752545716987778711334961360221041 : Int) * ((495 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G027082P01AtanDown * q11EdgeS005G027082P01AtanH0) + (((-q11EdgeS005G027082P01AtanDown) * q11EdgeS005G027082P01AtanP6) / (13 : Rat))) = N3.frac (-229012699564105954209881939837320737080769155815662608079629063310976910106734144196391679216270558706123452785752545716987778711334961360221041) (((6435 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-51379359247 : Int) * 68719476736 - (-3211209953 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := by decide +kernel
  have hBridge44 : (q11EdgeS005G027082P01AtanUp - q11EdgeS005G027082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((6435 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((6435 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt48 : ((-229012699564105954209881939837320737080769155815662608079629063310976910106734144196391679216270558706123452785752545716987778711334961360221041 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 468 : Nat) : Int)) * (((6435 * 2 ^ 468 : Nat) : Int) : Int) = (-229012699559645421839465078931973963262028969907759239934618218395671401081420372167459378995204999880303418239488367606353620715155099183821681 : Int) * ((6435 * 2 ^ 468 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G027082P01AtanDown * q11EdgeS005G027082P01AtanH0) + (((-q11EdgeS005G027082P01AtanDown) * q11EdgeS005G027082P01AtanP6) / (13 : Rat))) + (q11EdgeS005G027082P01AtanUp - q11EdgeS005G027082P01AtanDown)) = N3.frac (-229012699559645421839465078931973963262028969907759239934618218395671401081420372167459378995204999880303418239488367606353620715155099183821681) (((6435 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G027082P01AtanSeries.lo = N3.frac (-229012699564105958032213096535036534918791997248663458858712961083548164184959300785237335604955304740155714325997369889860532755006912335367311) (((6435 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_dc337027af0d7155
  have hBridge53 : q11EdgeS005G027082P01AtanSeries.hi = N3.frac (-229012699559645421839465078931973963262028969907759239934618218395671401081420372167459378995204999880303418239488367606353620715155099183821681) (((6435 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_8c4292cd0a429bad
  have hInt54 : (((6435 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (((6435 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt56 : (-229012699564105958032213096535036534918791997248663458858712961083548164184959300785237335604955304740155714325997369889860532755006912335367311 : Int) * ((6435 * 2 ^ 468 : Nat) : Int) = (-229012699564105958032213096535036534918791997248663458858712961083548164184959300785237335604955304740155714325997369889860532755006912335367311 : Int) * ((6435 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G027082P01AtanDown * q11EdgeS005G027082P01AtanH0) - (((-q11EdgeS005G027082P01AtanDown) * q11EdgeS005G027082P01AtanP6) / (13 : Rat))) = q11EdgeS005G027082P01AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((6435 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (((6435 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt60 : (-229012699559645421839465078931973963262028969907759239934618218395671401081420372167459378995204999880303418239488367606353620715155099183821681 : Int) * ((6435 * 2 ^ 468 : Nat) : Int) = (-229012699559645421839465078931973963262028969907759239934618218395671401081420372167459378995204999880303418239488367606353620715155099183821681 : Int) * ((6435 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G027082P01AtanDown * q11EdgeS005G027082P01AtanH0) + (((-q11EdgeS005G027082P01AtanDown) * q11EdgeS005G027082P01AtanP6) / (13 : Rat))) + (q11EdgeS005G027082P01AtanUp - q11EdgeS005G027082P01AtanDown)) = q11EdgeS005G027082P01AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_0d03aeb5fc327fce : q11EdgeS005G027082P01AtanShifted.lo = N3.frac (195017240113022850936277044434387234490273287714310725700191196069421928740125891662482795113445619334574933108485956516847028601760710511699248249047398829729) (((613689422607421875 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G027082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_82614f8397339986 : q11EdgeS005G027082P01AtanShifted.hi = N3.frac (39003448022689648163437439084219502298492528249117053516833405828804250837623635319926005458282390095461510923536971571571279348853919072736893195556172315923) (((122737884521484375 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G027082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082P01AtanShifted_exact : atanS q11EdgeS005G027082P01AtanReduced = q11EdgeS005G027082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G027082P01AtanReduced q11EdgeS005G027082P01AtanRatio q11EdgeS005G027082P01AtanIndex q11EdgeS005G027082P01AtanSeries q11EdgeS005G027082P01AtanShifted
    q11EdgeS005G027082P01AtanIndex_exact q11EdgeS005G027082P01AtanRatio_exact q11EdgeS005G027082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G027082P01AtanSeries.lo = N3.frac (-229012699564105958032213096535036534918791997248663458858712961083548164184959300785237335604955304740155714325997369889860532755006912335367311) (((6435 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_dc337027af0d7155
  have hBridge9 : q11EdgeS005G027082P01AtanSeries.hi = N3.frac (-229012699559645421839465078931973963262028969907759239934618218395671401081420372167459378995204999880303418239488367606353620715155099183821681) (((6435 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_8c4292cd0a429bad
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((6435 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt12 : (((613689422607421875 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((463647609000806116214 : Int) * ((6435 * 2 ^ 468 : Nat) : Int) + (-229012699564105958032213096535036534918791997248663458858712961083548164184959300785237335604955304740155714325997369889860532755006912335367311 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 468 : Nat) : Int) : Int) = (195017240113022850936277044434387234490273287714310725700191196069421928740125891662482795113445619334574933108485956516847028601760710511699248249047398829729 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G027082P01AtanSeries.lo) = N3.frac (195017240113022850936277044434387234490273287714310725700191196069421928740125891662482795113445619334574933108485956516847028601760710511699248249047398829729) (((613689422607421875 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((6435 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt17 : (((122737884521484375 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt18 : ((463647609000806116215 : Int) * ((6435 * 2 ^ 468 : Nat) : Int) + (-229012699559645421839465078931973963262028969907759239934618218395671401081420372167459378995204999880303418239488367606353620715155099183821681 : Int) * 1000000000000000000000) * (((122737884521484375 * 2 ^ 468 : Nat) : Int) : Int) = (39003448022689648163437439084219502298492528249117053516833405828804250837623635319926005458282390095461510923536971571571279348853919072736893195556172315923 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G027082P01AtanSeries.hi) = N3.frac (39003448022689648163437439084219502298492528249117053516833405828804250837623635319926005458282390095461510923536971571571279348853919072736893195556172315923) (((122737884521484375 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G027082P01AtanShifted.lo = N3.frac (195017240113022850936277044434387234490273287714310725700191196069421928740125891662482795113445619334574933108485956516847028601760710511699248249047398829729) (((613689422607421875 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_0d03aeb5fc327fce
  have hBridge21 : q11EdgeS005G027082P01AtanShifted.hi = N3.frac (39003448022689648163437439084219502298492528249117053516833405828804250837623635319926005458282390095461510923536971571571279348853919072736893195556172315923) (((122737884521484375 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_82614f8397339986
  have hInt22 : (((613689422607421875 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (195017240113022850936277044434387234490273287714310725700191196069421928740125891662482795113445619334574933108485956516847028601760710511699248249047398829729 : Int) * ((613689422607421875 * 2 ^ 468 : Nat) : Int) = (195017240113022850936277044434387234490273287714310725700191196069421928740125891662482795113445619334574933108485956516847028601760710511699248249047398829729 : Int) * ((613689422607421875 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G027082P01AtanSeries.lo) = q11EdgeS005G027082P01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((122737884521484375 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt27 : (((122737884521484375 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt28 : (39003448022689648163437439084219502298492528249117053516833405828804250837623635319926005458282390095461510923536971571571279348853919072736893195556172315923 : Int) * ((122737884521484375 * 2 ^ 468 : Nat) : Int) = (39003448022689648163437439084219502298492528249117053516833405828804250837623635319926005458282390095461510923536971571571279348853919072736893195556172315923 : Int) * ((122737884521484375 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G027082P01AtanSeries.hi) = q11EdgeS005G027082P01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G027082P01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_00b0d679bf5f2c09 : q11EdgeS005G027082P01AtanPositive.lo = N3.frac (195017240113022850936277044434387234490273287714310725700191196069421928740125891662482795113445619334574933108485956516847028601760710511699248249047398829729) (((613689422607421875 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G027082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6fad6da8fe77e222 : q11EdgeS005G027082P01AtanPositive.hi = N3.frac (39003448022689648163437439084219502298492528249117053516833405828804250837623635319926005458282390095461510923536971571571279348853919072736893195556172315923) (((122737884521484375 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G027082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082P01AtanPositive_exact : atanP q11EdgeS005G027082P01AtanMagnitude = q11EdgeS005G027082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G027082P01AtanMagnitude q11EdgeS005G027082P01AtanReduced q11EdgeS005G027082P01AtanShifted q11EdgeS005G027082P01AtanPositive
    q11EdgeS005G027082P01AtanReduced_exact q11EdgeS005G027082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G027082P01AtanMagnitude = N3.frac (2001057804689789798257) (4517855603037500000000) := by simp only [q11EdgeS005G027082P01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (4517855603037500000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (2001057804689789798257 : Int) * 1 ≤ (1 : Int) * 4517855603037500000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G027082P01AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G027082P01AtanShifted.lo = N3.frac (195017240113022850936277044434387234490273287714310725700191196069421928740125891662482795113445619334574933108485956516847028601760710511699248249047398829729) (((613689422607421875 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_0d03aeb5fc327fce
  have hBridge10 : q11EdgeS005G027082P01AtanShifted.hi = N3.frac (39003448022689648163437439084219502298492528249117053516833405828804250837623635319926005458282390095461510923536971571571279348853919072736893195556172315923) (((122737884521484375 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_82614f8397339986
  have hBridge11 : q11EdgeS005G027082P01AtanPositive.lo = N3.frac (195017240113022850936277044434387234490273287714310725700191196069421928740125891662482795113445619334574933108485956516847028601760710511699248249047398829729) (((613689422607421875 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_00b0d679bf5f2c09
  have hBridge12 : q11EdgeS005G027082P01AtanPositive.hi = N3.frac (39003448022689648163437439084219502298492528249117053516833405828804250837623635319926005458282390095461510923536971571571279348853919072736893195556172315923) (((122737884521484375 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_6fad6da8fe77e222
  have hInt13 : (((613689422607421875 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt14 : (((613689422607421875 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt15 : (195017240113022850936277044434387234490273287714310725700191196069421928740125891662482795113445619334574933108485956516847028601760710511699248249047398829729 : Int) * ((613689422607421875 * 2 ^ 468 : Nat) : Int) = (195017240113022850936277044434387234490273287714310725700191196069421928740125891662482795113445619334574933108485956516847028601760710511699248249047398829729 : Int) * ((613689422607421875 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G027082P01AtanShifted.lo = q11EdgeS005G027082P01AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((122737884521484375 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt18 : (((122737884521484375 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt19 : (39003448022689648163437439084219502298492528249117053516833405828804250837623635319926005458282390095461510923536971571571279348853919072736893195556172315923 : Int) * ((122737884521484375 * 2 ^ 468 : Nat) : Int) = (39003448022689648163437439084219502298492528249117053516833405828804250837623635319926005458282390095461510923536971571571279348853919072736893195556172315923 : Int) * ((122737884521484375 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G027082P01AtanShifted.hi = q11EdgeS005G027082P01AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G027082P01AtanValue_exact : atanI q11EdgeS005G027082P01AtanArgument = q11EdgeS005G027082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G027082P01AtanArgument q11EdgeS005G027082P01AtanMagnitude q11EdgeS005G027082P01AtanPositive q11EdgeS005G027082P01AtanValue
    q11EdgeS005G027082P01AtanMagnitude_exact q11EdgeS005G027082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G027082P01AtanArgument = N3.frac (-2001057804689789798257) (4517855603037500000000) := by simp only [q11EdgeS005G027082P01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (4517855603037500000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-2001057804689789798257 : Int) * 1 < (0 : Int) * 4517855603037500000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G027082P01AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G027082P01AtanPositive.lo = N3.frac (195017240113022850936277044434387234490273287714310725700191196069421928740125891662482795113445619334574933108485956516847028601760710511699248249047398829729) (((613689422607421875 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_00b0d679bf5f2c09
  have hBridge10 : q11EdgeS005G027082P01AtanPositive.hi = N3.frac (39003448022689648163437439084219502298492528249117053516833405828804250837623635319926005458282390095461510923536971571571279348853919072736893195556172315923) (((122737884521484375 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_6fad6da8fe77e222
  have hBridge11 : (-q11EdgeS005G027082P01AtanPositive.hi) = N3.frac (-39003448022689648163437439084219502298492528249117053516833405828804250837623635319926005458282390095461510923536971571571279348853919072736893195556172315923) (((122737884521484375 * 2 ^ 468 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (39003448022689648163437439084219502298492528249117053516833405828804250837623635319926005458282390095461510923536971571571279348853919072736893195556172315923) (((122737884521484375 * 2 ^ 468 : Nat) : Int)))
  have hInt12 : 0 < ((122737884521484375 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt13 : (-458443926841 : Int) * ((122737884521484375 * 2 ^ 468 : Nat) : Int) ≤ (-39003448022689648163437439084219502298492528249117053516833405828804250837623635319926005458282390095461510923536971571571279348853919072736893195556172315923 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 69387795718536608563541647921214746819999617894273059347493075780675073247870922267316831339309395138300763380794835064562759416177943460174687275554546122752 rfl
  have hInt14 : (-39003448022689648163437439084219502298492528249117053516833405828804250837623635319926005458282390095461510923536971571571279348853919072736893195556172315923 : Int) * 1099511627776 < ((-458443926841 : Int)+1) * ((122737884521484375 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 24156348098307998250156326153971436751314025226184775010734712853873203132323390464763956887551975749369373149931622035483143813424762767025312724445453877247 rfl
  have hBridge15 : (rdn (-q11EdgeS005G027082P01AtanPositive.hi)) = N3.frac (-458443926841) 1099511627776 := root129_rdn_cert (-458443926841 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G027082P01AtanPositive.lo) = N3.frac (-195017240113022850936277044434387234490273287714310725700191196069421928740125891662482795113445619334574933108485956516847028601760710511699248249047398829729) (((613689422607421875 * 2 ^ 468 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (195017240113022850936277044434387234490273287714310725700191196069421928740125891662482795113445619334574933108485956516847028601760710511699248249047398829729) (((613689422607421875 * 2 ^ 468 : Nat) : Int)))
  have hInt17 : 0 < ((613689422607421875 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : ((-458443926839 : Int)-1) * ((613689422607421875 * 2 ^ 468 : Nat) : Int) < (-195017240113022850936277044434387234490273287714310725700191196069421928740125891662482795113445619334574933108485956516847028601760710511699248249047398829729 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 346939379907418908548967579215216433192235144668034079444689598044211626670742149444946691630826989568146905454381519057765805081691756174376671345989749047295 rfl
  have hInt19 : (-195017240113022850936277044434387234490273287714310725700191196069421928740125891662482795113445619334574933108485956516847028601760710511699248249047398829729 : Int) * 1099511627776 ≤ (-458443926839 : Int) * ((613689422607421875 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 120781339176804125519522291160714484664333070934255092346449345128529755230229414215457249503479864870203777199250766442463711066321774961623328654010250952704 rfl
  have hBridge20 : (rup (-q11EdgeS005G027082P01AtanPositive.lo)) = N3.frac (-458443926839) 1099511627776 := root129_rup_cert (-458443926839 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G027082P01AtanValue.lo = N3.frac (-458443926841) (1099511627776) := by simp only [q11EdgeS005G027082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G027082P01AtanValue.hi = N3.frac (-458443926839) (1099511627776) := by simp only [q11EdgeS005G027082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-458443926841 : Int) * 1099511627776 = (-458443926841 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G027082P01AtanPositive.hi)) = q11EdgeS005G027082P01AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-458443926839 : Int) * 1099511627776 = (-458443926839 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G027082P01AtanPositive.lo)) = q11EdgeS005G027082P01AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G027082P01 : EV := ⟨⟨((61910596343 : Rat) / 549755813888), ((123821192689 : Rat) / 1099511627776)⟩, ⟨((-179775370457 : Rat) / 549755813888), ((-359550740913 : Rat) / 1099511627776)⟩, ⟨((-458443926841 : Rat) / 1099511627776), ((-458443926839 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G027082P01AtU_exact : edge q11EdgeS005G027082P01U q11EdgeS005G027082Y = q11EdgeS005G027082P01 := by
  refine q11Edge082_exact q11EdgeS005G027082P01U q11EdgeS005G027082Y q11EdgeS005G027082P01LogArgument q11EdgeS005G027082P01AtanArgument q11EdgeS005G027082P01LogValue q11EdgeS005G027082P01AtanValue q11EdgeS005G027082P01
    q11EdgeS005G027082P01LogArgument_exact q11EdgeS005G027082P01AtanArgument_exact q11EdgeS005G027082P01LogValue_exact q11EdgeS005G027082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G027082P01U = N3.frac (-2001057804689789798257) (6852499628122219722500) := by simp only [q11EdgeS005G027082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (6852499628122219722500 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-2001057804689789798257 : Int) * 1 < (0 : Int) * 6852499628122219722500 := by decide +kernel
  have hBridge19 : q11EdgeS005G027082P01U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (2740999851248887889 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 2740999851248887889 ≤ (1807142241215000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G027082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G027082P01LogValue.lo = N3.frac (-179775370457) (274877906944) := by simp only [q11EdgeS005G027082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G027082P01LogValue.hi = N3.frac (-359550740913) (549755813888) := by simp only [q11EdgeS005G027082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-179775370457 : Int) * (549755813888 : Int) = (-179775370457 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082P01LogValue.lo) = N3.frac (-179775370457) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-359550740913 : Int) * (1099511627776 : Int) = (-359550740913 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082P01LogValue.hi) = N3.frac (-359550740913) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G027082P01AtanValue.lo = N3.frac (-458443926841) (1099511627776) := by simp only [q11EdgeS005G027082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G027082P01AtanValue.hi = N3.frac (-458443926839) (1099511627776) := by simp only [q11EdgeS005G027082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-359550740913 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-1459062368689 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082P01LogValue.hi) - (1 : Rat)) = N3.frac (-1459062368689) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (6852499628122219722500 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (7534403020451096473360306012160000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-2001057804689789798257 : Int) * (-1459062368689 : Int) * (7534403020451096473360306012160000 : Int) = (2919668140394295035898365863575073 : Int) * 6852499628122219722500 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G027082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082P01LogValue.hi) - (1 : Rat))) = N3.frac (2919668140394295035898365863575073) (7534403020451096473360306012160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (47090018877819352958501912576 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (1807142241215000000 : Int) * (-458443926841 : Int) * (47090018877819352958501912576 : Int) = (-12944896647232034921122109375 : Int) * 2740999851248887889 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G027082Y * q11EdgeS005G027082P01AtanValue.lo) = N3.frac (-12944896647232034921122109375) (47090018877819352958501912576) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (7534403020451096473360306012160000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (47090018877819352958501912576 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (7534403020451096473360306012160000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((2919668140394295035898365863575073 : Int) * 47090018877819352958501912576 + (-12944896647232034921122109375 : Int) * 7534403020451096473360306012160000) * (7534403020451096473360306012160000 : Int) = (848484676837169448518828363575073 : Int) * 7534403020451096473360306012160000 * 47090018877819352958501912576 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G027082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G027082Y * q11EdgeS005G027082P01AtanValue.lo)) = N3.frac (848484676837169448518828363575073) (7534403020451096473360306012160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-179775370457 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-729531184345 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082P01LogValue.lo) - (1 : Rat)) = N3.frac (-729531184345) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (6852499628122219722500 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (753440302045109647336030601216000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-2001057804689789798257 : Int) * (-729531184345 : Int) * (753440302045109647336030601216000 : Int) = (291966814039629609370305565337333 : Int) * 6852499628122219722500 * 549755813888 := by decide +kernel
  have hBridge67 : (q11EdgeS005G027082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082P01LogValue.lo) - (1 : Rat))) = N3.frac (291966814039629609370305565337333) (753440302045109647336030601216000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (47090018877819352958501912576 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (1807142241215000000 : Int) * (-458443926839 : Int) * (47090018877819352958501912576 : Int) = (-12944896647175561726084140625 : Int) * 2740999851248887889 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G027082Y * q11EdgeS005G027082P01AtanValue.hi) = N3.frac (-12944896647175561726084140625) (47090018877819352958501912576) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (753440302045109647336030601216000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (47090018877819352958501912576 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (753440302045109647336030601216000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((291966814039629609370305565337333 : Int) * 47090018877819352958501912576 + (-12944896647175561726084140625 : Int) * 753440302045109647336030601216000) * (753440302045109647336030601216000 : Int) = (84848467684820621752959315337333 : Int) * 753440302045109647336030601216000 * 47090018877819352958501912576 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G027082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G027082Y * q11EdgeS005G027082P01AtanValue.hi)) = N3.frac (84848467684820621752959315337333) (753440302045109647336030601216000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (7534403020451096473360306012160000 : Nat) := by decide +kernel
  have hInt79 : (123821192686 : Int) * 7534403020451096473360306012160000 ≤ (848484676837169448518828363575073 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (848484676837169448518828363575073 : Int) * 1099511627776 < ((123821192686 : Int)+1) * 7534403020451096473360306012160000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G027082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G027082Y * q11EdgeS005G027082P01AtanValue.lo))) = N3.frac (123821192686) 1099511627776 := root129_rdn_cert (123821192686 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (753440302045109647336030601216000 : Nat) := by decide +kernel
  have hInt83 : ((123821192689 : Int)-1) * 753440302045109647336030601216000 < (84848467684820621752959315337333 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (84848467684820621752959315337333 : Int) * 1099511627776 ≤ (123821192689 : Int) * 753440302045109647336030601216000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G027082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G027082Y * q11EdgeS005G027082P01AtanValue.hi))) = N3.frac (123821192689) 1099511627776 := root129_rup_cert (123821192689 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G027082P01.g.lo = N3.frac (61910596343) (549755813888) := by simp only [q11EdgeS005G027082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (123821192686 : Int) * 549755813888 = (61910596343 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G027082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G027082Y * q11EdgeS005G027082P01AtanValue.lo))) = q11EdgeS005G027082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G027082P01.g.hi = N3.frac (123821192689) (1099511627776) := by simp only [q11EdgeS005G027082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (123821192689 : Int) * 1099511627776 = (123821192689 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G027082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G027082Y * q11EdgeS005G027082P01AtanValue.hi))) = q11EdgeS005G027082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G027082P01.l.lo = N3.frac (-179775370457) (549755813888) := by simp only [q11EdgeS005G027082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-179775370457 : Int) * 549755813888 = (-179775370457 : Int) * 549755813888 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082P01LogValue.lo) = q11EdgeS005G027082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G027082P01.l.hi = N3.frac (-359550740913) (1099511627776) := by simp only [q11EdgeS005G027082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-359550740913 : Int) * 1099511627776 = (-359550740913 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082P01LogValue.hi) = q11EdgeS005G027082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G027082P01.a.lo = N3.frac (-458443926841) (1099511627776) := by simp only [q11EdgeS005G027082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-458443926841 : Int) * 1099511627776 = (-458443926841 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G027082P01AtanValue.lo = q11EdgeS005G027082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G027082P01.a.hi = N3.frac (-458443926839) (1099511627776) := by simp only [q11EdgeS005G027082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-458443926839 : Int) * 1099511627776 = (-458443926839 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G027082P01AtanValue.hi = q11EdgeS005G027082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G027082P01_exact : edge (q11EdgeS005G027082X - pinnedEdge 1) q11EdgeS005G027082Y = q11EdgeS005G027082P01 := by
  rw [q11EdgeS005G027082P01U_exact]
  exact q11EdgeS005G027082P01AtU_exact

end Li2Lean.P0.Q11Data
end
