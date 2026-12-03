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

def q11EdgeS005G027082E0U : Rat := ((1137259111712085195361 : Rat) / 13704999256244439445000)
def q11EdgeS005G027082E0LogArgument : Rat := ((82937435286761492190877714693594313535920321 : Rat) / 187827004613660638359783856482271908025000000)
def q11EdgeS005G027082E0AtanArgument : Rat := ((1137259111712085195361 : Rat) / 9035711206075000000000)
theorem q11EdgeS005G027082E0U_exact : q11EdgeS005G027082X = q11EdgeS005G027082E0U := by
  have hBridge1 : q11EdgeS005G027082X = N3.frac (1137259111712085195361) (13704999256244439445000) := by simp only [q11EdgeS005G027082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G027082E0U = N3.frac (1137259111712085195361) (13704999256244439445000) := by simp only [q11EdgeS005G027082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (13704999256244439445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (13704999256244439445000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1137259111712085195361 : Int) * 13704999256244439445000 = (1137259111712085195361 : Int) * 13704999256244439445000 := by decide +kernel
  have hBridge6 : q11EdgeS005G027082X = q11EdgeS005G027082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS005G027082E0LogArgument_exact : q11EdgeS005G027082E0U ^ 2 + q11EdgeS005G027082Y ^ 2 = q11EdgeS005G027082E0LogArgument := by
  have hBridge1 : q11EdgeS005G027082E0U = N3.frac (1137259111712085195361) (13704999256244439445000) := by simp only [q11EdgeS005G027082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (13704999256244439445000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (13704999256244439445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (187827004613660638359783856482271908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1137259111712085195361 : Int) * (1137259111712085195361 : Int) * (187827004613660638359783856482271908025000000 : Int) = (1293358287172161073972089693594313535920321 : Int) * 13704999256244439445000 * 13704999256244439445000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G027082E0U * q11EdgeS005G027082E0U) = N3.frac (1293358287172161073972089693594313535920321) (187827004613660638359783856482271908025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082E0U ^ 2) = (q11EdgeS005G027082E0U * q11EdgeS005G027082E0U) := pow_two q11EdgeS005G027082E0U
  have hBridge8 : (q11EdgeS005G027082E0U ^ 2) = N3.frac (1293358287172161073972089693594313535920321) (187827004613660638359783856482271908025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1293358287172161073972089693594313535920321 : Int) * 7513080184546425534391354259290876321 + (3265763079983573244676225000000000000 : Int) * 187827004613660638359783856482271908025000000) * (187827004613660638359783856482271908025000000 : Int) = (82937435286761492190877714693594313535920321 : Int) * 187827004613660638359783856482271908025000000 * 7513080184546425534391354259290876321 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G027082E0U ^ 2) + (q11EdgeS005G027082Y ^ 2)) = N3.frac (82937435286761492190877714693594313535920321) (187827004613660638359783856482271908025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G027082E0LogArgument = N3.frac (82937435286761492190877714693594313535920321) (187827004613660638359783856482271908025000000) := by simp only [q11EdgeS005G027082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (187827004613660638359783856482271908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (187827004613660638359783856482271908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (82937435286761492190877714693594313535920321 : Int) * 187827004613660638359783856482271908025000000 = (82937435286761492190877714693594313535920321 : Int) * 187827004613660638359783856482271908025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G027082E0U ^ 2) + (q11EdgeS005G027082Y ^ 2)) = q11EdgeS005G027082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G027082E0AtanArgument_exact : q11EdgeS005G027082E0U / q11EdgeS005G027082Y = q11EdgeS005G027082E0AtanArgument := by
  have hBridge1 : q11EdgeS005G027082E0U = N3.frac (1137259111712085195361) (13704999256244439445000) := by simp only [q11EdgeS005G027082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G027082Y = N3.frac (1807142241215000000) (2740999851248887889) := by simp only [q11EdgeS005G027082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (13704999256244439445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (9035711206075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1807142241215000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1137259111712085195361 : Int) * 2740999851248887889 * (9035711206075000000000 : Int) = (1137259111712085195361 : Int) * 13704999256244439445000 * (1807142241215000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G027082E0U / q11EdgeS005G027082Y) = N3.frac (1137259111712085195361) (9035711206075000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G027082E0AtanArgument = N3.frac (1137259111712085195361) (9035711206075000000000) := by simp only [q11EdgeS005G027082E0AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (9035711206075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (9035711206075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1137259111712085195361 : Int) * 9035711206075000000000 = (1137259111712085195361 : Int) * 9035711206075000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G027082E0U / q11EdgeS005G027082Y) = q11EdgeS005G027082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G027082E0LogK : Int := -1
def q11EdgeS005G027082E0LogDown : Rat := ((485503533761 : Rat) / 549755813888)
def q11EdgeS005G027082E0LogUp : Rat := ((971007067523 : Rat) / 1099511627776)
def q11EdgeS005G027082E0LogY : Rat := ((-64252280127 : Rat) / 1035259347649)
theorem q11EdgeS005G027082E0LogK_exact : logRed q11EdgeS005G027082E0LogArgument = q11EdgeS005G027082E0LogK := by
  have hBridge1 : q11EdgeS005G027082E0LogArgument = N3.frac (82937435286761492190877714693594313535920321) (187827004613660638359783856482271908025000000) := by simp only [q11EdgeS005G027082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (187827004613660638359783856482271908025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (35894148630336469710518428410527599797774081 : Int) * 82937435286761492190877714693594313535920321 + (-15849524062448978598630214057782505531968383 : Int) * 187827004613660638359783856482271908025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G027082E0LogArgument.num = (82937435286761492190877714693594313535920321 : Int) ∧ q11EdgeS005G027082E0LogArgument.den = (187827004613660638359783856482271908025000000 : Nat) := N3.canonical hInt2 (35894148630336469710518428410527599797774081) (-15849524062448978598630214057782505531968383) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 82937435286761492190877714693594313535920321 := by decide +kernel
  have hInt6 : (82937435286761492190877714693594313535920321 : Nat) < 2 ^ (145 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 82937435286761492190877714693594313535920321 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 147 ≤ 187827004613660638359783856482271908025000000 := by decide +kernel
  have hInt9 : (187827004613660638359783856482271908025000000 : Nat) < 2 ^ (147 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 187827004613660638359783856482271908025000000 = 147 := N3.log2 hInt8 hInt9
  have hInt11 : (-2 : Int) < 0 := by decide +kernel
  have hInt12 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge13 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge13]
  have hBridge16 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge15
  have hBridge17 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge16.trans hBridge14
  have hInt18 : (187827004613660638359783856482271908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (46956751153415159589945964120567977006250000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (82937435286761492190877714693594313535920321 : Int) * 4 * (46956751153415159589945964120567977006250000 : Int) = (82937435286761492190877714693594313535920321 : Int) * 187827004613660638359783856482271908025000000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G027082E0LogArgument / pow2z (-2 : Int)) = N3.frac (82937435286761492190877714693594313535920321) (46956751153415159589945964120567977006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : 0 < (46956751153415159589945964120567977006250000 : Int) := by decide +kernel
  have hInt42 : (4 : Int) * 46956751153415159589945964120567977006250000 < (82937435286761492190877714693594313535920321 : Int) * 3 := by decide +kernel
  have hBridge43 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS005G027082E0LogArgument / pow2z (-2 : Int)) := by simpa only [hBridge31, hBridge23] using N3.lt hInt40 hInt41 hInt42
  have hInt44 : (145 : Int) - 147 = -2 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G027082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G027082E0LogArgument.den : Int) = -2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 82937435286761492190877714693594313535920321 : Int) - (Nat.log2 187827004613660638359783856482271908025000000 : Int)) = -2
    rw [hBridge7, hBridge10]
    exact hInt44
  exact root129_logRed_upper q11EdgeS005G027082E0LogArgument (-2) he hBridge43
theorem q11EdgeS005G027082E0LogDown_exact : rdn (q11EdgeS005G027082E0LogArgument / pow2z q11EdgeS005G027082E0LogK) = q11EdgeS005G027082E0LogDown := by
  have hInt1 : (-1 : Int) < 0 := by decide +kernel
  have hInt2 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge3 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge3]
  have hBridge6 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge5
  have hBridge7 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS005G027082E0LogK = pow2z (-1 : Int) := by simp only [q11EdgeS005G027082E0LogK]
  have hBridge9 : pow2z q11EdgeS005G027082E0LogK = N3.frac (1) (2) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS005G027082E0LogArgument = N3.frac (82937435286761492190877714693594313535920321) (187827004613660638359783856482271908025000000) := by simp only [q11EdgeS005G027082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (187827004613660638359783856482271908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (93913502306830319179891928241135954012500000 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (82937435286761492190877714693594313535920321 : Int) * 2 * (93913502306830319179891928241135954012500000 : Int) = (82937435286761492190877714693594313535920321 : Int) * 187827004613660638359783856482271908025000000 * (1 : Int) := by decide +kernel
  have hBridge16 : (q11EdgeS005G027082E0LogArgument / pow2z q11EdgeS005G027082E0LogK) = N3.frac (82937435286761492190877714693594313535920321) (93913502306830319179891928241135954012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (93913502306830319179891928241135954012500000 : Nat) := by decide +kernel
  have hInt18 : (971007067522 : Int) * 93913502306830319179891928241135954012500000 ≤ (82937435286761492190877714693594313535920321 : Int) * 1099511627776 := by decide +kernel
  have hInt19 : (82937435286761492190877714693594313535920321 : Int) * 1099511627776 < ((971007067522 : Int)+1) * 93913502306830319179891928241135954012500000 := by decide +kernel
  have hBridge20 : (rdn (q11EdgeS005G027082E0LogArgument / pow2z q11EdgeS005G027082E0LogK)) = N3.frac (971007067522) 1099511627776 := root129_rdn_cert (971007067522 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G027082E0LogDown = N3.frac (485503533761) (549755813888) := by simp only [q11EdgeS005G027082E0LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (971007067522 : Int) * 549755813888 = (485503533761 : Int) * 1099511627776 := by decide +kernel
  have hBridge25 : (rdn (q11EdgeS005G027082E0LogArgument / pow2z q11EdgeS005G027082E0LogK)) = q11EdgeS005G027082E0LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS005G027082E0LogUp_exact : rup (q11EdgeS005G027082E0LogArgument / pow2z q11EdgeS005G027082E0LogK) = q11EdgeS005G027082E0LogUp := by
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
  have hBridge15 : pow2z q11EdgeS005G027082E0LogK = pow2z (-1 : Int) := by simp only [q11EdgeS005G027082E0LogK]
  have hBridge16 : pow2z q11EdgeS005G027082E0LogK = N3.frac (1) (2) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS005G027082E0LogArgument = N3.frac (82937435286761492190877714693594313535920321) (187827004613660638359783856482271908025000000) := by simp only [q11EdgeS005G027082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt18 : (187827004613660638359783856482271908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (93913502306830319179891928241135954012500000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (82937435286761492190877714693594313535920321 : Int) * 2 * (93913502306830319179891928241135954012500000 : Int) = (82937435286761492190877714693594313535920321 : Int) * 187827004613660638359783856482271908025000000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G027082E0LogArgument / pow2z q11EdgeS005G027082E0LogK) = N3.frac (82937435286761492190877714693594313535920321) (93913502306830319179891928241135954012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (93913502306830319179891928241135954012500000 : Nat) := by decide +kernel
  have hInt25 : ((971007067523 : Int)-1) * 93913502306830319179891928241135954012500000 < (82937435286761492190877714693594313535920321 : Int) * 1099511627776 := by decide +kernel
  have hInt26 : (82937435286761492190877714693594313535920321 : Int) * 1099511627776 ≤ (971007067523 : Int) * 93913502306830319179891928241135954012500000 := by decide +kernel
  have hBridge27 : (rup (q11EdgeS005G027082E0LogArgument / pow2z q11EdgeS005G027082E0LogK)) = N3.frac (971007067523) 1099511627776 := root129_rup_cert (971007067523 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS005G027082E0LogUp = N3.frac (971007067523) (1099511627776) := by simp only [q11EdgeS005G027082E0LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt29 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (971007067523 : Int) * 1099511627776 = (971007067523 : Int) * 1099511627776 := by decide +kernel
  have hBridge32 : (rup (q11EdgeS005G027082E0LogArgument / pow2z q11EdgeS005G027082E0LogK)) = q11EdgeS005G027082E0LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS005G027082E0LogY_exact : logCoordinate q11EdgeS005G027082E0LogDown = q11EdgeS005G027082E0LogY := by
  have hBridge1 : q11EdgeS005G027082E0LogDown = N3.frac (485503533761) (549755813888) := by simp only [q11EdgeS005G027082E0LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((485503533761 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-64252280127 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G027082E0LogDown - (1 : Rat)) = N3.frac (-64252280127) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((485503533761 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1035259347649 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G027082E0LogDown + (1 : Rat)) = N3.frac (1035259347649) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1035259347649 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1035259347649 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-64252280127 : Int) * 549755813888 * (1035259347649 : Int) = (-64252280127 : Int) * 549755813888 * (1035259347649 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G027082E0LogDown - (1 : Rat)) / (q11EdgeS005G027082E0LogDown + (1 : Rat))) = N3.frac (-64252280127) (1035259347649) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G027082E0LogDown = ((q11EdgeS005G027082E0LogDown - (1 : Rat)) / (q11EdgeS005G027082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G027082E0LogDown = N3.frac (-64252280127) (1035259347649) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G027082E0LogY = N3.frac (-64252280127) (1035259347649) := by simp only [q11EdgeS005G027082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1035259347649 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1035259347649 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-64252280127 : Int) * 1035259347649 = (-64252280127 : Int) * 1035259347649 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G027082E0LogDown = q11EdgeS005G027082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G027082E0LogH0 : Rat := ((77877652610750541610776904953181445970484295675152976985144215333039010153952586802905170418042854913292062961433371963796 : Rat) / 77777556515267847671789379584303279885982202541320200332499236161607962520866965797635258093978164013696082074595814480055)
def q11EdgeS005G027082E0LogH1 : Rat := ((72737991274644515184822422302314100352160142971690788101029418487575635261118850704326414824152087 : Rat) / 217709423956648128208526788556269570208973160034928123534515932694014154089170470377720912527552165)
def q11EdgeS005G027082E0LogH2 : Rat := ((13579522486478247863308390298953885749250554711188485275907262691427250336 : Rat) / 67710754451712667358819021955342228703109670211601831012269795651415088055)
def q11EdgeS005G027082E0LogH3 : Rat := ((12673384007447003767713575213100929464280236999735 : Rat) / 88447867700935689319575236564008122796517249068877)
def q11EdgeS005G027082E0LogH4 : Rat := ((11826536285354629772324372 : Rat) / 106104429772568671140892899)
def q11EdgeS005G027082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G027082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G027082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G027082E0LogP1 : Rat := ((4128355501518479136129 : Rat) / 1071761916894633041827201)
def q11EdgeS005G027082E0LogP2 : Rat := ((17043319146917893388852590605859074113104641 : Rat) / 1148673606505658302851626448883222373980743494401)
def q11EdgeS005G027082E0LogP3 : Rat := ((70360880364313717755265959102944042901451754333058422103860674689 : Rat) / 1231104626394775770160345853733495067329266731120033291132178102753001601)
def q11EdgeS005G027082E0LogP4 : Rat := ((290474727543698069253278889162374688323723422031153743313428872928802135517527815738881 : Rat) / 1319451054282715928536525991250118607327110060817746203239490501175843358116184668955884318348801)
def q11EdgeS005G027082E0LogP5 : Rat := ((1199182939507107227889016081405104081318024826957157892536172334086181489625344885372021966176404310717131649 : Rat) / 1414137391186688139487079628805514179745130955296730915136349748392872045833944832684277419890512072976292401356287536001)
def q11EdgeS005G027082E0LogP6 : Rat := ((4950653485641267687388759977717894237761526229396257556974595832723906009440439945925060507588569150358337862334401262854285246721 : Rat) / 1515618601130620429910076993288144512848090048541291920622669114903219079361832161024646186493848030139752635558701597439980831413294015108563201)
theorem q11EdgeS005G027082E0LogH6_exact : hsum (q11EdgeS005G027082E0LogY ^ 2) 6 0 = q11EdgeS005G027082E0LogH6 := by
  have hBridge1 : q11EdgeS005G027082E0LogY = N3.frac (-64252280127) (1035259347649) := by simp only [q11EdgeS005G027082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1035259347649 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1035259347649 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1071761916894633041827201 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-64252280127 : Int) * (-64252280127 : Int) * (1071761916894633041827201 : Int) = (4128355501518479136129 : Int) * 1035259347649 * 1035259347649 := by decide +kernel
  have hBridge6 : (q11EdgeS005G027082E0LogY * q11EdgeS005G027082E0LogY) = N3.frac (4128355501518479136129) (1071761916894633041827201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082E0LogY ^ 2) = (q11EdgeS005G027082E0LogY * q11EdgeS005G027082E0LogY) := pow_two q11EdgeS005G027082E0LogY
  have hBridge8 : (q11EdgeS005G027082E0LogY ^ 2) = N3.frac (4128355501518479136129) (1071761916894633041827201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082E0LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G027082E0LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G027082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G027082E0LogH5_exact : hsum (q11EdgeS005G027082E0LogY ^ 2) 5 1 = q11EdgeS005G027082E0LogH5 := by
  have hBridge1 : q11EdgeS005G027082E0LogY = N3.frac (-64252280127) (1035259347649) := by simp only [q11EdgeS005G027082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1035259347649 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1035259347649 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1071761916894633041827201 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-64252280127 : Int) * (-64252280127 : Int) * (1071761916894633041827201 : Int) = (4128355501518479136129 : Int) * 1035259347649 * 1035259347649 := by decide +kernel
  have hBridge6 : (q11EdgeS005G027082E0LogY * q11EdgeS005G027082E0LogY) = N3.frac (4128355501518479136129) (1071761916894633041827201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082E0LogY ^ 2) = (q11EdgeS005G027082E0LogY * q11EdgeS005G027082E0LogY) := pow_two q11EdgeS005G027082E0LogY
  have hBridge8 : (q11EdgeS005G027082E0LogY ^ 2) = N3.frac (4128355501518479136129) (1071761916894633041827201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082E0LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G027082E0LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G027082E0LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G027082E0LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1071761916894633041827201 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (4128355501518479136129 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1071761916894633041827201 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G027082E0LogY ^ 2) * q11EdgeS005G027082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G027082E0LogY ^ 2) * q11EdgeS005G027082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G027082E0LogY ^ 2) * q11EdgeS005G027082E0LogH6)) = q11EdgeS005G027082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G027082E0LogY ^ 2) 5 0 q11EdgeS005G027082E0LogH6 q11EdgeS005G027082E0LogH5 q11EdgeS005G027082E0LogH6_exact hBridge32
theorem q11EdgeS005G027082E0LogH4_exact : hsum (q11EdgeS005G027082E0LogY ^ 2) 4 2 = q11EdgeS005G027082E0LogH4 := by
  have hBridge1 : q11EdgeS005G027082E0LogY = N3.frac (-64252280127) (1035259347649) := by simp only [q11EdgeS005G027082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1035259347649 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1035259347649 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1071761916894633041827201 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-64252280127 : Int) * (-64252280127 : Int) * (1071761916894633041827201 : Int) = (4128355501518479136129 : Int) * 1035259347649 * 1035259347649 := by decide +kernel
  have hBridge6 : (q11EdgeS005G027082E0LogY * q11EdgeS005G027082E0LogY) = N3.frac (4128355501518479136129) (1071761916894633041827201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082E0LogY ^ 2) = (q11EdgeS005G027082E0LogY * q11EdgeS005G027082E0LogY) := pow_two q11EdgeS005G027082E0LogY
  have hBridge8 : (q11EdgeS005G027082E0LogY ^ 2) = N3.frac (4128355501518479136129) (1071761916894633041827201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082E0LogH4 = N3.frac (11826536285354629772324372) (106104429772568671140892899) := by simp only [q11EdgeS005G027082E0LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G027082E0LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G027082E0LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1071761916894633041827201 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (11789381085840963460099211 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (4128355501518479136129 : Int) * (1 : Int) * (11789381085840963460099211 : Int) = (4128355501518479136129 : Int) * 1071761916894633041827201 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G027082E0LogY ^ 2) * q11EdgeS005G027082E0LogH5) = N3.frac (4128355501518479136129) (11789381085840963460099211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (11789381085840963460099211 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (106104429772568671140892899 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 11789381085840963460099211 + (4128355501518479136129 : Int) * 9) * (106104429772568671140892899 : Int) = (11826536285354629772324372 : Int) * 9 * 11789381085840963460099211 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G027082E0LogY ^ 2) * q11EdgeS005G027082E0LogH5)) = N3.frac (11826536285354629772324372) (106104429772568671140892899) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (106104429772568671140892899 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (106104429772568671140892899 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11826536285354629772324372 : Int) * 106104429772568671140892899 = (11826536285354629772324372 : Int) * 106104429772568671140892899 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G027082E0LogY ^ 2) * q11EdgeS005G027082E0LogH5)) = q11EdgeS005G027082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G027082E0LogY ^ 2) 4 1 q11EdgeS005G027082E0LogH5 q11EdgeS005G027082E0LogH4 q11EdgeS005G027082E0LogH5_exact hBridge32
theorem q11EdgeS005G027082E0LogH3_exact : hsum (q11EdgeS005G027082E0LogY ^ 2) 3 3 = q11EdgeS005G027082E0LogH3 := by
  have hBridge1 : q11EdgeS005G027082E0LogY = N3.frac (-64252280127) (1035259347649) := by simp only [q11EdgeS005G027082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1035259347649 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1035259347649 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1071761916894633041827201 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-64252280127 : Int) * (-64252280127 : Int) * (1071761916894633041827201 : Int) = (4128355501518479136129 : Int) * 1035259347649 * 1035259347649 := by decide +kernel
  have hBridge6 : (q11EdgeS005G027082E0LogY * q11EdgeS005G027082E0LogY) = N3.frac (4128355501518479136129) (1071761916894633041827201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082E0LogY ^ 2) = (q11EdgeS005G027082E0LogY * q11EdgeS005G027082E0LogY) := pow_two q11EdgeS005G027082E0LogY
  have hBridge8 : (q11EdgeS005G027082E0LogY ^ 2) = N3.frac (4128355501518479136129) (1071761916894633041827201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082E0LogH3 = N3.frac (12673384007447003767713575213100929464280236999735) (88447867700935689319575236564008122796517249068877) := by simp only [q11EdgeS005G027082E0LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G027082E0LogH4 = N3.frac (11826536285354629772324372) (106104429772568671140892899) := by simp only [q11EdgeS005G027082E0LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1071761916894633041827201 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (106104429772568671140892899 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (12635409671562241331367890937715446113788178438411 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (4128355501518479136129 : Int) * (11826536285354629772324372 : Int) * (12635409671562241331367890937715446113788178438411 : Int) = (5424905126394633763669182197926192927436937332 : Int) * 1071761916894633041827201 * 106104429772568671140892899 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G027082E0LogY ^ 2) * q11EdgeS005G027082E0LogH4) = N3.frac (5424905126394633763669182197926192927436937332) (12635409671562241331367890937715446113788178438411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (12635409671562241331367890937715446113788178438411 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (88447867700935689319575236564008122796517249068877 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 12635409671562241331367890937715446113788178438411 + (5424905126394633763669182197926192927436937332 : Int) * 7) * (88447867700935689319575236564008122796517249068877 : Int) = (12673384007447003767713575213100929464280236999735 : Int) * 7 * 12635409671562241331367890937715446113788178438411 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G027082E0LogY ^ 2) * q11EdgeS005G027082E0LogH4)) = N3.frac (12673384007447003767713575213100929464280236999735) (88447867700935689319575236564008122796517249068877) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (88447867700935689319575236564008122796517249068877 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (88447867700935689319575236564008122796517249068877 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (12673384007447003767713575213100929464280236999735 : Int) * 88447867700935689319575236564008122796517249068877 = (12673384007447003767713575213100929464280236999735 : Int) * 88447867700935689319575236564008122796517249068877 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G027082E0LogY ^ 2) * q11EdgeS005G027082E0LogH4)) = q11EdgeS005G027082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G027082E0LogY ^ 2) 3 2 q11EdgeS005G027082E0LogH4 q11EdgeS005G027082E0LogH3 q11EdgeS005G027082E0LogH4_exact hBridge32
theorem q11EdgeS005G027082E0LogH2_exact : hsum (q11EdgeS005G027082E0LogY ^ 2) 2 4 = q11EdgeS005G027082E0LogH2 := by
  have hBridge1 : q11EdgeS005G027082E0LogY = N3.frac (-64252280127) (1035259347649) := by simp only [q11EdgeS005G027082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1035259347649 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1035259347649 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1071761916894633041827201 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-64252280127 : Int) * (-64252280127 : Int) * (1071761916894633041827201 : Int) = (4128355501518479136129 : Int) * 1035259347649 * 1035259347649 := by decide +kernel
  have hBridge6 : (q11EdgeS005G027082E0LogY * q11EdgeS005G027082E0LogY) = N3.frac (4128355501518479136129) (1071761916894633041827201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082E0LogY ^ 2) = (q11EdgeS005G027082E0LogY * q11EdgeS005G027082E0LogY) := pow_two q11EdgeS005G027082E0LogY
  have hBridge8 : (q11EdgeS005G027082E0LogY ^ 2) = N3.frac (4128355501518479136129) (1071761916894633041827201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082E0LogH2 = N3.frac (13579522486478247863308390298953885749250554711188485275907262691427250336) (67710754451712667358819021955342228703109670211601831012269795651415088055) := by simp only [q11EdgeS005G027082E0LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G027082E0LogH3 = N3.frac (12673384007447003767713575213100929464280236999735) (88447867700935689319575236564008122796517249068877) := by simp only [q11EdgeS005G027082E0LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1071761916894633041827201 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (88447867700935689319575236564008122796517249068877 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (13542150890342533471763804391068445740621934042320366202453959130283017611 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (4128355501518479136129 : Int) * (12673384007447003767713575213100929464280236999735 : Int) * (13542150890342533471763804391068445740621934042320366202453959130283017611 : Int) = (7474319227142878308917181577088001725724133773623814690660712228846545 : Int) * 1071761916894633041827201 * 88447867700935689319575236564008122796517249068877 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G027082E0LogY ^ 2) * q11EdgeS005G027082E0LogH3) = N3.frac (7474319227142878308917181577088001725724133773623814690660712228846545) (13542150890342533471763804391068445740621934042320366202453959130283017611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (13542150890342533471763804391068445740621934042320366202453959130283017611 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (67710754451712667358819021955342228703109670211601831012269795651415088055 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 13542150890342533471763804391068445740621934042320366202453959130283017611 + (7474319227142878308917181577088001725724133773623814690660712228846545 : Int) * 5) * (67710754451712667358819021955342228703109670211601831012269795651415088055 : Int) = (13579522486478247863308390298953885749250554711188485275907262691427250336 : Int) * 5 * 13542150890342533471763804391068445740621934042320366202453959130283017611 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G027082E0LogY ^ 2) * q11EdgeS005G027082E0LogH3)) = N3.frac (13579522486478247863308390298953885749250554711188485275907262691427250336) (67710754451712667358819021955342228703109670211601831012269795651415088055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (67710754451712667358819021955342228703109670211601831012269795651415088055 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (67710754451712667358819021955342228703109670211601831012269795651415088055 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (13579522486478247863308390298953885749250554711188485275907262691427250336 : Int) * 67710754451712667358819021955342228703109670211601831012269795651415088055 = (13579522486478247863308390298953885749250554711188485275907262691427250336 : Int) * 67710754451712667358819021955342228703109670211601831012269795651415088055 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G027082E0LogY ^ 2) * q11EdgeS005G027082E0LogH3)) = q11EdgeS005G027082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G027082E0LogY ^ 2) 2 3 q11EdgeS005G027082E0LogH3 q11EdgeS005G027082E0LogH2 q11EdgeS005G027082E0LogH3_exact hBridge32
theorem q11EdgeS005G027082E0LogH1_exact : hsum (q11EdgeS005G027082E0LogY ^ 2) 1 5 = q11EdgeS005G027082E0LogH1 := by
  have hBridge1 : q11EdgeS005G027082E0LogY = N3.frac (-64252280127) (1035259347649) := by simp only [q11EdgeS005G027082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1035259347649 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1035259347649 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1071761916894633041827201 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-64252280127 : Int) * (-64252280127 : Int) * (1071761916894633041827201 : Int) = (4128355501518479136129 : Int) * 1035259347649 * 1035259347649 := by decide +kernel
  have hBridge6 : (q11EdgeS005G027082E0LogY * q11EdgeS005G027082E0LogY) = N3.frac (4128355501518479136129) (1071761916894633041827201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082E0LogY ^ 2) = (q11EdgeS005G027082E0LogY * q11EdgeS005G027082E0LogY) := pow_two q11EdgeS005G027082E0LogY
  have hBridge8 : (q11EdgeS005G027082E0LogY ^ 2) = N3.frac (4128355501518479136129) (1071761916894633041827201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082E0LogH1 = N3.frac (72737991274644515184822422302314100352160142971690788101029418487575635261118850704326414824152087) (217709423956648128208526788556269570208973160034928123534515932694014154089170470377720912527552165) := by simp only [q11EdgeS005G027082E0LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G027082E0LogH2 = N3.frac (13579522486478247863308390298953885749250554711188485275907262691427250336) (67710754451712667358819021955342228703109670211601831012269795651415088055) := by simp only [q11EdgeS005G027082E0LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1071761916894633041827201 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (67710754451712667358819021955342228703109670211601831012269795651415088055 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (72569807985549376069508929518756523402991053344976041178171977564671384696390156792573637509184055 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (4128355501518479136129 : Int) * (13579522486478247863308390298953885749250554711188485275907262691427250336 : Int) * (72569807985549376069508929518756523402991053344976041178171977564671384696390156792573637509184055 : Int) = (56061096365046371771164261185858983056363208904915640952480307634750188242897970584259104989344 : Int) * 1071761916894633041827201 * 67710754451712667358819021955342228703109670211601831012269795651415088055 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G027082E0LogY ^ 2) * q11EdgeS005G027082E0LogH2) = N3.frac (56061096365046371771164261185858983056363208904915640952480307634750188242897970584259104989344) (72569807985549376069508929518756523402991053344976041178171977564671384696390156792573637509184055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (72569807985549376069508929518756523402991053344976041178171977564671384696390156792573637509184055 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (217709423956648128208526788556269570208973160034928123534515932694014154089170470377720912527552165 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 72569807985549376069508929518756523402991053344976041178171977564671384696390156792573637509184055 + (56061096365046371771164261185858983056363208904915640952480307634750188242897970584259104989344 : Int) * 3) * (217709423956648128208526788556269570208973160034928123534515932694014154089170470377720912527552165 : Int) = (72737991274644515184822422302314100352160142971690788101029418487575635261118850704326414824152087 : Int) * 3 * 72569807985549376069508929518756523402991053344976041178171977564671384696390156792573637509184055 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G027082E0LogY ^ 2) * q11EdgeS005G027082E0LogH2)) = N3.frac (72737991274644515184822422302314100352160142971690788101029418487575635261118850704326414824152087) (217709423956648128208526788556269570208973160034928123534515932694014154089170470377720912527552165) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (217709423956648128208526788556269570208973160034928123534515932694014154089170470377720912527552165 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (217709423956648128208526788556269570208973160034928123534515932694014154089170470377720912527552165 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (72737991274644515184822422302314100352160142971690788101029418487575635261118850704326414824152087 : Int) * 217709423956648128208526788556269570208973160034928123534515932694014154089170470377720912527552165 = (72737991274644515184822422302314100352160142971690788101029418487575635261118850704326414824152087 : Int) * 217709423956648128208526788556269570208973160034928123534515932694014154089170470377720912527552165 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G027082E0LogY ^ 2) * q11EdgeS005G027082E0LogH2)) = q11EdgeS005G027082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G027082E0LogY ^ 2) 1 4 q11EdgeS005G027082E0LogH2 q11EdgeS005G027082E0LogH1 q11EdgeS005G027082E0LogH2_exact hBridge32
theorem q11EdgeS005G027082E0LogH0_exact : hsum (q11EdgeS005G027082E0LogY ^ 2) 0 6 = q11EdgeS005G027082E0LogH0 := by
  have hBridge1 : q11EdgeS005G027082E0LogY = N3.frac (-64252280127) (1035259347649) := by simp only [q11EdgeS005G027082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1035259347649 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1035259347649 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1071761916894633041827201 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-64252280127 : Int) * (-64252280127 : Int) * (1071761916894633041827201 : Int) = (4128355501518479136129 : Int) * 1035259347649 * 1035259347649 := by decide +kernel
  have hBridge6 : (q11EdgeS005G027082E0LogY * q11EdgeS005G027082E0LogY) = N3.frac (4128355501518479136129) (1071761916894633041827201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082E0LogY ^ 2) = (q11EdgeS005G027082E0LogY * q11EdgeS005G027082E0LogY) := pow_two q11EdgeS005G027082E0LogY
  have hBridge8 : (q11EdgeS005G027082E0LogY ^ 2) = N3.frac (4128355501518479136129) (1071761916894633041827201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082E0LogH0 = N3.frac (77877652610750541610776904953181445970484295675152976985144215333039010153952586802905170418042854913292062961433371963796) (77777556515267847671789379584303279885982202541320200332499236161607962520866965797635258093978164013696082074595814480055) := by simp only [q11EdgeS005G027082E0LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G027082E0LogH1 = N3.frac (72737991274644515184822422302314100352160142971690788101029418487575635261118850704326414824152087) (217709423956648128208526788556269570208973160034928123534515932694014154089170470377720912527552165) := by simp only [q11EdgeS005G027082E0LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1071761916894633041827201 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (217709423956648128208526788556269570208973160034928123534515932694014154089170470377720912527552165 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (77777556515267847671789379584303279885982202541320200332499236161607962520866965797635258093978164013696082074595814480055 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (4128355501518479136129 : Int) * (72737991274644515184822422302314100352160142971690788101029418487575635261118850704326414824152087 : Int) * (77777556515267847671789379584303279885982202541320200332499236161607962520866965797635258093978164013696082074595814480055 : Int) = (100096095482693938987525368878166084502093133832776652644979171431047633085621005269912324064690899595980886837557483741 : Int) * 1071761916894633041827201 * 217709423956648128208526788556269570208973160034928123534515932694014154089170470377720912527552165 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G027082E0LogY ^ 2) * q11EdgeS005G027082E0LogH1) = N3.frac (100096095482693938987525368878166084502093133832776652644979171431047633085621005269912324064690899595980886837557483741) (77777556515267847671789379584303279885982202541320200332499236161607962520866965797635258093978164013696082074595814480055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (77777556515267847671789379584303279885982202541320200332499236161607962520866965797635258093978164013696082074595814480055 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (77777556515267847671789379584303279885982202541320200332499236161607962520866965797635258093978164013696082074595814480055 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 77777556515267847671789379584303279885982202541320200332499236161607962520866965797635258093978164013696082074595814480055 + (100096095482693938987525368878166084502093133832776652644979171431047633085621005269912324064690899595980886837557483741 : Int) * 1) * (77777556515267847671789379584303279885982202541320200332499236161607962520866965797635258093978164013696082074595814480055 : Int) = (77877652610750541610776904953181445970484295675152976985144215333039010153952586802905170418042854913292062961433371963796 : Int) * 1 * 77777556515267847671789379584303279885982202541320200332499236161607962520866965797635258093978164013696082074595814480055 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G027082E0LogY ^ 2) * q11EdgeS005G027082E0LogH1)) = N3.frac (77877652610750541610776904953181445970484295675152976985144215333039010153952586802905170418042854913292062961433371963796) (77777556515267847671789379584303279885982202541320200332499236161607962520866965797635258093978164013696082074595814480055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (77777556515267847671789379584303279885982202541320200332499236161607962520866965797635258093978164013696082074595814480055 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (77777556515267847671789379584303279885982202541320200332499236161607962520866965797635258093978164013696082074595814480055 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (77877652610750541610776904953181445970484295675152976985144215333039010153952586802905170418042854913292062961433371963796 : Int) * 77777556515267847671789379584303279885982202541320200332499236161607962520866965797635258093978164013696082074595814480055 = (77877652610750541610776904953181445970484295675152976985144215333039010153952586802905170418042854913292062961433371963796 : Int) * 77777556515267847671789379584303279885982202541320200332499236161607962520866965797635258093978164013696082074595814480055 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G027082E0LogY ^ 2) * q11EdgeS005G027082E0LogH1)) = q11EdgeS005G027082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G027082E0LogY ^ 2) 0 5 q11EdgeS005G027082E0LogH1 q11EdgeS005G027082E0LogH0 q11EdgeS005G027082E0LogH1_exact hBridge32
theorem q11EdgeS005G027082E0LogP0_exact : (q11EdgeS005G027082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G027082E0LogP0 := by
  have hBridge1 : q11EdgeS005G027082E0LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G027082E0LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G027082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G027082E0LogP1_exact : (q11EdgeS005G027082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G027082E0LogP1 := by
  have hBridge1 : q11EdgeS005G027082E0LogP1 = N3.frac (4128355501518479136129) (1071761916894633041827201) := by simp only [q11EdgeS005G027082E0LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G027082E0LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G027082E0LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G027082E0LogY = N3.frac (-64252280127) (1035259347649) := by simp only [q11EdgeS005G027082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1035259347649 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1035259347649 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1071761916894633041827201 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-64252280127 : Int) * (-64252280127 : Int) * (1071761916894633041827201 : Int) = (4128355501518479136129 : Int) * 1035259347649 * 1035259347649 := by decide +kernel
  have hBridge8 : (q11EdgeS005G027082E0LogY * q11EdgeS005G027082E0LogY) = N3.frac (4128355501518479136129) (1071761916894633041827201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082E0LogY ^ 2) = (q11EdgeS005G027082E0LogY * q11EdgeS005G027082E0LogY) := pow_two q11EdgeS005G027082E0LogY
  have hBridge10 : (q11EdgeS005G027082E0LogY ^ 2) = N3.frac (4128355501518479136129) (1071761916894633041827201) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1071761916894633041827201 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1071761916894633041827201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (4128355501518479136129 : Int) * (1071761916894633041827201 : Int) = (4128355501518479136129 : Int) * 1 * 1071761916894633041827201 := by decide +kernel
  have hBridge15 : (q11EdgeS005G027082E0LogP0 * (q11EdgeS005G027082E0LogY ^ 2)) = N3.frac (4128355501518479136129) (1071761916894633041827201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1071761916894633041827201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1071761916894633041827201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4128355501518479136129 : Int) * 1071761916894633041827201 = (4128355501518479136129 : Int) * 1071761916894633041827201 := by decide +kernel
  have hBridge19 : (q11EdgeS005G027082E0LogP0 * (q11EdgeS005G027082E0LogY ^ 2)) = q11EdgeS005G027082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082E0LogY ^ 2) 0 q11EdgeS005G027082E0LogP0 q11EdgeS005G027082E0LogP1 q11EdgeS005G027082E0LogP0_exact hBridge19
theorem q11EdgeS005G027082E0LogP2_exact : (q11EdgeS005G027082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G027082E0LogP2 := by
  have hBridge1 : q11EdgeS005G027082E0LogP2 = N3.frac (17043319146917893388852590605859074113104641) (1148673606505658302851626448883222373980743494401) := by simp only [q11EdgeS005G027082E0LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G027082E0LogP1 = N3.frac (4128355501518479136129) (1071761916894633041827201) := by simp only [q11EdgeS005G027082E0LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G027082E0LogY = N3.frac (-64252280127) (1035259347649) := by simp only [q11EdgeS005G027082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1035259347649 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1035259347649 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1071761916894633041827201 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-64252280127 : Int) * (-64252280127 : Int) * (1071761916894633041827201 : Int) = (4128355501518479136129 : Int) * 1035259347649 * 1035259347649 := by decide +kernel
  have hBridge8 : (q11EdgeS005G027082E0LogY * q11EdgeS005G027082E0LogY) = N3.frac (4128355501518479136129) (1071761916894633041827201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082E0LogY ^ 2) = (q11EdgeS005G027082E0LogY * q11EdgeS005G027082E0LogY) := pow_two q11EdgeS005G027082E0LogY
  have hBridge10 : (q11EdgeS005G027082E0LogY ^ 2) = N3.frac (4128355501518479136129) (1071761916894633041827201) := hBridge9.trans hBridge8
  have hInt11 : (1071761916894633041827201 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1071761916894633041827201 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1148673606505658302851626448883222373980743494401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4128355501518479136129 : Int) * (4128355501518479136129 : Int) * (1148673606505658302851626448883222373980743494401 : Int) = (17043319146917893388852590605859074113104641 : Int) * 1071761916894633041827201 * 1071761916894633041827201 := by decide +kernel
  have hBridge15 : (q11EdgeS005G027082E0LogP1 * (q11EdgeS005G027082E0LogY ^ 2)) = N3.frac (17043319146917893388852590605859074113104641) (1148673606505658302851626448883222373980743494401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1148673606505658302851626448883222373980743494401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1148673606505658302851626448883222373980743494401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (17043319146917893388852590605859074113104641 : Int) * 1148673606505658302851626448883222373980743494401 = (17043319146917893388852590605859074113104641 : Int) * 1148673606505658302851626448883222373980743494401 := by decide +kernel
  have hBridge19 : (q11EdgeS005G027082E0LogP1 * (q11EdgeS005G027082E0LogY ^ 2)) = q11EdgeS005G027082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082E0LogY ^ 2) 1 q11EdgeS005G027082E0LogP1 q11EdgeS005G027082E0LogP2 q11EdgeS005G027082E0LogP1_exact hBridge19
theorem q11EdgeS005G027082E0LogP3_exact : (q11EdgeS005G027082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G027082E0LogP3 := by
  have hBridge1 : q11EdgeS005G027082E0LogP3 = N3.frac (70360880364313717755265959102944042901451754333058422103860674689) (1231104626394775770160345853733495067329266731120033291132178102753001601) := by simp only [q11EdgeS005G027082E0LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G027082E0LogP2 = N3.frac (17043319146917893388852590605859074113104641) (1148673606505658302851626448883222373980743494401) := by simp only [q11EdgeS005G027082E0LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G027082E0LogY = N3.frac (-64252280127) (1035259347649) := by simp only [q11EdgeS005G027082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1035259347649 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1035259347649 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1071761916894633041827201 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-64252280127 : Int) * (-64252280127 : Int) * (1071761916894633041827201 : Int) = (4128355501518479136129 : Int) * 1035259347649 * 1035259347649 := by decide +kernel
  have hBridge8 : (q11EdgeS005G027082E0LogY * q11EdgeS005G027082E0LogY) = N3.frac (4128355501518479136129) (1071761916894633041827201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082E0LogY ^ 2) = (q11EdgeS005G027082E0LogY * q11EdgeS005G027082E0LogY) := pow_two q11EdgeS005G027082E0LogY
  have hBridge10 : (q11EdgeS005G027082E0LogY ^ 2) = N3.frac (4128355501518479136129) (1071761916894633041827201) := hBridge9.trans hBridge8
  have hInt11 : (1148673606505658302851626448883222373980743494401 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1071761916894633041827201 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1231104626394775770160345853733495067329266731120033291132178102753001601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (17043319146917893388852590605859074113104641 : Int) * (4128355501518479136129 : Int) * (1231104626394775770160345853733495067329266731120033291132178102753001601 : Int) = (70360880364313717755265959102944042901451754333058422103860674689 : Int) * 1148673606505658302851626448883222373980743494401 * 1071761916894633041827201 := by decide +kernel
  have hBridge15 : (q11EdgeS005G027082E0LogP2 * (q11EdgeS005G027082E0LogY ^ 2)) = N3.frac (70360880364313717755265959102944042901451754333058422103860674689) (1231104626394775770160345853733495067329266731120033291132178102753001601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1231104626394775770160345853733495067329266731120033291132178102753001601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1231104626394775770160345853733495067329266731120033291132178102753001601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (70360880364313717755265959102944042901451754333058422103860674689 : Int) * 1231104626394775770160345853733495067329266731120033291132178102753001601 = (70360880364313717755265959102944042901451754333058422103860674689 : Int) * 1231104626394775770160345853733495067329266731120033291132178102753001601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G027082E0LogP2 * (q11EdgeS005G027082E0LogY ^ 2)) = q11EdgeS005G027082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082E0LogY ^ 2) 2 q11EdgeS005G027082E0LogP2 q11EdgeS005G027082E0LogP3 q11EdgeS005G027082E0LogP2_exact hBridge19
theorem q11EdgeS005G027082E0LogP4_exact : (q11EdgeS005G027082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G027082E0LogP4 := by
  have hBridge1 : q11EdgeS005G027082E0LogP4 = N3.frac (290474727543698069253278889162374688323723422031153743313428872928802135517527815738881) (1319451054282715928536525991250118607327110060817746203239490501175843358116184668955884318348801) := by simp only [q11EdgeS005G027082E0LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G027082E0LogP3 = N3.frac (70360880364313717755265959102944042901451754333058422103860674689) (1231104626394775770160345853733495067329266731120033291132178102753001601) := by simp only [q11EdgeS005G027082E0LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G027082E0LogY = N3.frac (-64252280127) (1035259347649) := by simp only [q11EdgeS005G027082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1035259347649 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1035259347649 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1071761916894633041827201 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-64252280127 : Int) * (-64252280127 : Int) * (1071761916894633041827201 : Int) = (4128355501518479136129 : Int) * 1035259347649 * 1035259347649 := by decide +kernel
  have hBridge8 : (q11EdgeS005G027082E0LogY * q11EdgeS005G027082E0LogY) = N3.frac (4128355501518479136129) (1071761916894633041827201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082E0LogY ^ 2) = (q11EdgeS005G027082E0LogY * q11EdgeS005G027082E0LogY) := pow_two q11EdgeS005G027082E0LogY
  have hBridge10 : (q11EdgeS005G027082E0LogY ^ 2) = N3.frac (4128355501518479136129) (1071761916894633041827201) := hBridge9.trans hBridge8
  have hInt11 : (1231104626394775770160345853733495067329266731120033291132178102753001601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1071761916894633041827201 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1319451054282715928536525991250118607327110060817746203239490501175843358116184668955884318348801 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (70360880364313717755265959102944042901451754333058422103860674689 : Int) * (4128355501518479136129 : Int) * (1319451054282715928536525991250118607327110060817746203239490501175843358116184668955884318348801 : Int) = (290474727543698069253278889162374688323723422031153743313428872928802135517527815738881 : Int) * 1231104626394775770160345853733495067329266731120033291132178102753001601 * 1071761916894633041827201 := by decide +kernel
  have hBridge15 : (q11EdgeS005G027082E0LogP3 * (q11EdgeS005G027082E0LogY ^ 2)) = N3.frac (290474727543698069253278889162374688323723422031153743313428872928802135517527815738881) (1319451054282715928536525991250118607327110060817746203239490501175843358116184668955884318348801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1319451054282715928536525991250118607327110060817746203239490501175843358116184668955884318348801 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1319451054282715928536525991250118607327110060817746203239490501175843358116184668955884318348801 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (290474727543698069253278889162374688323723422031153743313428872928802135517527815738881 : Int) * 1319451054282715928536525991250118607327110060817746203239490501175843358116184668955884318348801 = (290474727543698069253278889162374688323723422031153743313428872928802135517527815738881 : Int) * 1319451054282715928536525991250118607327110060817746203239490501175843358116184668955884318348801 := by decide +kernel
  have hBridge19 : (q11EdgeS005G027082E0LogP3 * (q11EdgeS005G027082E0LogY ^ 2)) = q11EdgeS005G027082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082E0LogY ^ 2) 3 q11EdgeS005G027082E0LogP3 q11EdgeS005G027082E0LogP4 q11EdgeS005G027082E0LogP3_exact hBridge19
theorem q11EdgeS005G027082E0LogP5_exact : (q11EdgeS005G027082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G027082E0LogP5 := by
  have hBridge1 : q11EdgeS005G027082E0LogP5 = N3.frac (1199182939507107227889016081405104081318024826957157892536172334086181489625344885372021966176404310717131649) (1414137391186688139487079628805514179745130955296730915136349748392872045833944832684277419890512072976292401356287536001) := by simp only [q11EdgeS005G027082E0LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G027082E0LogP4 = N3.frac (290474727543698069253278889162374688323723422031153743313428872928802135517527815738881) (1319451054282715928536525991250118607327110060817746203239490501175843358116184668955884318348801) := by simp only [q11EdgeS005G027082E0LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G027082E0LogY = N3.frac (-64252280127) (1035259347649) := by simp only [q11EdgeS005G027082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1035259347649 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1035259347649 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1071761916894633041827201 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-64252280127 : Int) * (-64252280127 : Int) * (1071761916894633041827201 : Int) = (4128355501518479136129 : Int) * 1035259347649 * 1035259347649 := by decide +kernel
  have hBridge8 : (q11EdgeS005G027082E0LogY * q11EdgeS005G027082E0LogY) = N3.frac (4128355501518479136129) (1071761916894633041827201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082E0LogY ^ 2) = (q11EdgeS005G027082E0LogY * q11EdgeS005G027082E0LogY) := pow_two q11EdgeS005G027082E0LogY
  have hBridge10 : (q11EdgeS005G027082E0LogY ^ 2) = N3.frac (4128355501518479136129) (1071761916894633041827201) := hBridge9.trans hBridge8
  have hInt11 : (1319451054282715928536525991250118607327110060817746203239490501175843358116184668955884318348801 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1071761916894633041827201 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1414137391186688139487079628805514179745130955296730915136349748392872045833944832684277419890512072976292401356287536001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (290474727543698069253278889162374688323723422031153743313428872928802135517527815738881 : Int) * (4128355501518479136129 : Int) * (1414137391186688139487079628805514179745130955296730915136349748392872045833944832684277419890512072976292401356287536001 : Int) = (1199182939507107227889016081405104081318024826957157892536172334086181489625344885372021966176404310717131649 : Int) * 1319451054282715928536525991250118607327110060817746203239490501175843358116184668955884318348801 * 1071761916894633041827201 := by decide +kernel
  have hBridge15 : (q11EdgeS005G027082E0LogP4 * (q11EdgeS005G027082E0LogY ^ 2)) = N3.frac (1199182939507107227889016081405104081318024826957157892536172334086181489625344885372021966176404310717131649) (1414137391186688139487079628805514179745130955296730915136349748392872045833944832684277419890512072976292401356287536001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1414137391186688139487079628805514179745130955296730915136349748392872045833944832684277419890512072976292401356287536001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1414137391186688139487079628805514179745130955296730915136349748392872045833944832684277419890512072976292401356287536001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1199182939507107227889016081405104081318024826957157892536172334086181489625344885372021966176404310717131649 : Int) * 1414137391186688139487079628805514179745130955296730915136349748392872045833944832684277419890512072976292401356287536001 = (1199182939507107227889016081405104081318024826957157892536172334086181489625344885372021966176404310717131649 : Int) * 1414137391186688139487079628805514179745130955296730915136349748392872045833944832684277419890512072976292401356287536001 := by decide +kernel
  have hBridge19 : (q11EdgeS005G027082E0LogP4 * (q11EdgeS005G027082E0LogY ^ 2)) = q11EdgeS005G027082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082E0LogY ^ 2) 4 q11EdgeS005G027082E0LogP4 q11EdgeS005G027082E0LogP5 q11EdgeS005G027082E0LogP4_exact hBridge19
theorem q11EdgeS005G027082E0LogP6_exact : (q11EdgeS005G027082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G027082E0LogP6 := by
  have hBridge1 : q11EdgeS005G027082E0LogP6 = N3.frac (4950653485641267687388759977717894237761526229396257556974595832723906009440439945925060507588569150358337862334401262854285246721) (1515618601130620429910076993288144512848090048541291920622669114903219079361832161024646186493848030139752635558701597439980831413294015108563201) := by simp only [q11EdgeS005G027082E0LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G027082E0LogP5 = N3.frac (1199182939507107227889016081405104081318024826957157892536172334086181489625344885372021966176404310717131649) (1414137391186688139487079628805514179745130955296730915136349748392872045833944832684277419890512072976292401356287536001) := by simp only [q11EdgeS005G027082E0LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G027082E0LogY = N3.frac (-64252280127) (1035259347649) := by simp only [q11EdgeS005G027082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1035259347649 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1035259347649 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1071761916894633041827201 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-64252280127 : Int) * (-64252280127 : Int) * (1071761916894633041827201 : Int) = (4128355501518479136129 : Int) * 1035259347649 * 1035259347649 := by decide +kernel
  have hBridge8 : (q11EdgeS005G027082E0LogY * q11EdgeS005G027082E0LogY) = N3.frac (4128355501518479136129) (1071761916894633041827201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082E0LogY ^ 2) = (q11EdgeS005G027082E0LogY * q11EdgeS005G027082E0LogY) := pow_two q11EdgeS005G027082E0LogY
  have hBridge10 : (q11EdgeS005G027082E0LogY ^ 2) = N3.frac (4128355501518479136129) (1071761916894633041827201) := hBridge9.trans hBridge8
  have hInt11 : (1414137391186688139487079628805514179745130955296730915136349748392872045833944832684277419890512072976292401356287536001 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1071761916894633041827201 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1515618601130620429910076993288144512848090048541291920622669114903219079361832161024646186493848030139752635558701597439980831413294015108563201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1199182939507107227889016081405104081318024826957157892536172334086181489625344885372021966176404310717131649 : Int) * (4128355501518479136129 : Int) * (1515618601130620429910076993288144512848090048541291920622669114903219079361832161024646186493848030139752635558701597439980831413294015108563201 : Int) = (4950653485641267687388759977717894237761526229396257556974595832723906009440439945925060507588569150358337862334401262854285246721 : Int) * 1414137391186688139487079628805514179745130955296730915136349748392872045833944832684277419890512072976292401356287536001 * 1071761916894633041827201 := by decide +kernel
  have hBridge15 : (q11EdgeS005G027082E0LogP5 * (q11EdgeS005G027082E0LogY ^ 2)) = N3.frac (4950653485641267687388759977717894237761526229396257556974595832723906009440439945925060507588569150358337862334401262854285246721) (1515618601130620429910076993288144512848090048541291920622669114903219079361832161024646186493848030139752635558701597439980831413294015108563201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1515618601130620429910076993288144512848090048541291920622669114903219079361832161024646186493848030139752635558701597439980831413294015108563201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1515618601130620429910076993288144512848090048541291920622669114903219079361832161024646186493848030139752635558701597439980831413294015108563201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4950653485641267687388759977717894237761526229396257556974595832723906009440439945925060507588569150358337862334401262854285246721 : Int) * 1515618601130620429910076993288144512848090048541291920622669114903219079361832161024646186493848030139752635558701597439980831413294015108563201 = (4950653485641267687388759977717894237761526229396257556974595832723906009440439945925060507588569150358337862334401262854285246721 : Int) * 1515618601130620429910076993288144512848090048541291920622669114903219079361832161024646186493848030139752635558701597439980831413294015108563201 := by decide +kernel
  have hBridge19 : (q11EdgeS005G027082E0LogP5 * (q11EdgeS005G027082E0LogY ^ 2)) = q11EdgeS005G027082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082E0LogY ^ 2) 5 q11EdgeS005G027082E0LogP5 q11EdgeS005G027082E0LogP6 q11EdgeS005G027082E0LogP5_exact hBridge19
def q11EdgeS005G027082E0LogPositive : QI := ⟨((-898779088599 : Rat) / 1099511627776), ((-898779088597 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G027082E0LogPositive_exact : logPos q11EdgeS005G027082E0LogArgument q11EdgeS005G027082E0LogK = q11EdgeS005G027082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G027082E0LogArgument q11EdgeS005G027082E0LogK q11EdgeS005G027082E0LogDown q11EdgeS005G027082E0LogUp q11EdgeS005G027082E0LogY q11EdgeS005G027082E0LogH0 q11EdgeS005G027082E0LogP6 q11EdgeS005G027082E0LogPositive
    q11EdgeS005G027082E0LogDown_exact q11EdgeS005G027082E0LogUp_exact q11EdgeS005G027082E0LogY_exact q11EdgeS005G027082E0LogH0_exact q11EdgeS005G027082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G027082E0LogDown = N3.frac (485503533761) (549755813888) := by simp only [q11EdgeS005G027082E0LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G027082E0LogUp = N3.frac (971007067523) (1099511627776) := by simp only [q11EdgeS005G027082E0LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G027082E0LogY = N3.frac (-64252280127) (1035259347649) := by simp only [q11EdgeS005G027082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G027082E0LogH0 = N3.frac (77877652610750541610776904953181445970484295675152976985144215333039010153952586802905170418042854913292062961433371963796) (77777556515267847671789379584303279885982202541320200332499236161607962520866965797635258093978164013696082074595814480055) := by simp only [q11EdgeS005G027082E0LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G027082E0LogP6 = N3.frac (4950653485641267687388759977717894237761526229396257556974595832723906009440439945925060507588569150358337862334401262854285246721) (1515618601130620429910076993288144512848090048541291920622669114903219079361832161024646186493848030139752635558701597439980831413294015108563201) := by simp only [q11EdgeS005G027082E0LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (485503533761 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G027082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1035259347649 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-64252280127 : Int) * 1 < (0 : Int) * 1035259347649 := by decide +kernel
  have hBridge16 : q11EdgeS005G027082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G027082E0LogY) = N3.frac (64252280127) (1035259347649) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-64252280127) (1035259347649))
  have hInt18 : (1035259347649 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (77777556515267847671789379584303279885982202541320200332499236161607962520866965797635258093978164013696082074595814480055 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (80519942419729421689200976568972252334932998102551340563449152122457050018236776561573872241213581212069733429893225453967567421640695 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-64252280127 : Int) * (77877652610750541610776904953181445970484295675152976985144215333039010153952586802905170418042854913292062961433371963796 : Int) * (80519942419729421689200976568972252334932998102551340563449152122457050018236776561573872241213581212069733429893225453967567421640695 : Int) = (-5003816751179136691292607499153868086354472339574223670827470041072031078630559003536546347116763208979659925163738212864008694282092 : Int) * 1035259347649 * 77777556515267847671789379584303279885982202541320200332499236161607962520866965797635258093978164013696082074595814480055 := by decide +kernel
  have hBridge22 : (q11EdgeS005G027082E0LogY * q11EdgeS005G027082E0LogH0) = N3.frac (-5003816751179136691292607499153868086354472339574223670827470041072031078630559003536546347116763208979659925163738212864008694282092) (80519942419729421689200976568972252334932998102551340563449152122457050018236776561573872241213581212069733429893225453967567421640695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (80519942419729421689200976568972252334932998102551340563449152122457050018236776561573872241213581212069733429893225453967567421640695 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (80519942419729421689200976568972252334932998102551340563449152122457050018236776561573872241213581212069733429893225453967567421640695 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-5003816751179136691292607499153868086354472339574223670827470041072031078630559003536546347116763208979659925163738212864008694282092 : Int) * (80519942419729421689200976568972252334932998102551340563449152122457050018236776561573872241213581212069733429893225453967567421640695 : Int) = (-10007633502358273382585214998307736172708944679148447341654940082144062157261118007073092694233526417959319850327476425728017388564184 : Int) * 1 * 80519942419729421689200976568972252334932998102551340563449152122457050018236776561573872241213581212069733429893225453967567421640695 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G027082E0LogY * q11EdgeS005G027082E0LogH0)) = N3.frac (-10007633502358273382585214998307736172708944679148447341654940082144062157261118007073092694233526417959319850327476425728017388564184) (80519942419729421689200976568972252334932998102551340563449152122457050018236776561573872241213581212069733429893225453967567421640695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1035259347649 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1515618601130620429910076993288144512848090048541291920622669114903219079361832161024646186493848030139752635558701597439980831413294015108563201 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1569058324291176040107338235802847839856752602688466617783498717775886807870260722251803134440656706234224003790729856411168763959991408787527089380947264449 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (64252280127 : Int) * (4950653485641267687388759977717894237761526229396257556974595832723906009440439945925060507588569150358337862334401262854285246721 : Int) * (1569058324291176040107338235802847839856752602688466617783498717775886807870260722251803134440656706234224003790729856411168763959991408787527089380947264449 : Int) = (318090774571131703681496071239496418745212724714226402636172394066783242368185853927697719883005554311934306760820312089736095254681000213567 : Int) * 1035259347649 * 1515618601130620429910076993288144512848090048541291920622669114903219079361832161024646186493848030139752635558701597439980831413294015108563201 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G027082E0LogY) * q11EdgeS005G027082E0LogP6) = N3.frac (318090774571131703681496071239496418745212724714226402636172394066783242368185853927697719883005554311934306760820312089736095254681000213567) (1569058324291176040107338235802847839856752602688466617783498717775886807870260722251803134440656706234224003790729856411168763959991408787527089380947264449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1035259347649 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1035259347649 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (1071761916894633041827201 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-64252280127 : Int) * (-64252280127 : Int) * (1071761916894633041827201 : Int) = (4128355501518479136129 : Int) * 1035259347649 * 1035259347649 := by decide +kernel
  have hBridge37 : (q11EdgeS005G027082E0LogY * q11EdgeS005G027082E0LogY) = N3.frac (4128355501518479136129) (1071761916894633041827201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G027082E0LogY ^ 2) = (q11EdgeS005G027082E0LogY * q11EdgeS005G027082E0LogY) := pow_two q11EdgeS005G027082E0LogY
  have hBridge39 : (q11EdgeS005G027082E0LogY ^ 2) = N3.frac (4128355501518479136129) (1071761916894633041827201) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1071761916894633041827201 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1071761916894633041827201 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 1071761916894633041827201 - (4128355501518479136129 : Int) * 1) * (1071761916894633041827201 : Int) = (1067633561393114562691072 : Int) * 1 * 1071761916894633041827201 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G027082E0LogY ^ 2)) = N3.frac (1067633561393114562691072) (1071761916894633041827201) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1569058324291176040107338235802847839856752602688466617783498717775886807870260722251803134440656706234224003790729856411168763959991408787527089380947264449 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (1071761916894633041827201 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (1563014416158986201577354604959276378363970336489210656820310598468527910041459104343569634289887475267514909930760409224216789760740476280962197991066697728 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (1067633561393114562691072 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (318090774571131703681496071239496418745212724714226402636172394066783242368185853927697719883005554311934306760820312089736095254681000213567 : Int) * 1071761916894633041827201 * (1563014416158986201577354604959276378363970336489210656820310598468527910041459104343569634289887475267514909930760409224216789760740476280962197991066697728 : Int) = (318090774571131703681496071239496418745212724714226402636172394066783242368185853927697719883005554311934306760820312089736095254681000213567 : Int) * 1569058324291176040107338235802847839856752602688466617783498717775886807870260722251803134440656706234224003790729856411168763959991408787527089380947264449 * (1067633561393114562691072 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G027082E0LogY) * q11EdgeS005G027082E0LogP6) / ((1 : Rat) - (q11EdgeS005G027082E0LogY ^ 2))) = N3.frac (318090774571131703681496071239496418745212724714226402636172394066783242368185853927697719883005554311934306760820312089736095254681000213567) (1563014416158986201577354604959276378363970336489210656820310598468527910041459104343569634289887475267514909930760409224216789760740476280962197991066697728) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (1563014416158986201577354604959276378363970336489210656820310598468527910041459104343569634289887475267514909930760409224216789760740476280962197991066697728 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (781507208079493100788677302479638189181985168244605328410155299234263955020729552171784817144943737633757454965380204612108394880370238140481098995533348864 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (318090774571131703681496071239496418745212724714226402636172394066783242368185853927697719883005554311934306760820312089736095254681000213567 : Int) * (781507208079493100788677302479638189181985168244605328410155299234263955020729552171784817144943737633757454965380204612108394880370238140481098995533348864 : Int) = (318090774571131703681496071239496418745212724714226402636172394066783242368185853927697719883005554311934306760820312089736095254681000213567 : Int) * 1 * 1563014416158986201577354604959276378363970336489210656820310598468527910041459104343569634289887475267514909930760409224216789760740476280962197991066697728 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G027082E0LogY) * q11EdgeS005G027082E0LogP6) / ((1 : Rat) - (q11EdgeS005G027082E0LogY ^ 2)))) = N3.frac (318090774571131703681496071239496418745212724714226402636172394066783242368185853927697719883005554311934306760820312089736095254681000213567) (781507208079493100788677302479638189181985168244605328410155299234263955020729552171784817144943737633757454965380204612108394880370238140481098995533348864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-1 : Rat) = N3.frac (-1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-1 : Int)
  have hBridge61 : (q11EdgeS005G027082E0LogK : Rat) = (-1 : Rat) := by simp only [q11EdgeS005G027082E0LogK, Int.cast_ofNat, Int.cast_neg, Int.cast_one]
  have hBridge62 : (q11EdgeS005G027082E0LogK : Rat) = N3.frac (-1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (-1 : Int) * 1 < (0 : Int) * 1 := by decide +kernel
  have hBridge66 : (q11EdgeS005G027082E0LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((971007067523 : Int) * 549755813888 - (485503533761 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge71 : (q11EdgeS005G027082E0LogUp - q11EdgeS005G027082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (971007067522 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (485503533761 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 549755813888 * (971007067522 : Int) = (1 : Int) * 1099511627776 * (485503533761 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G027082E0LogUp - q11EdgeS005G027082E0LogDown) / q11EdgeS005G027082E0LogDown) = N3.frac (1) (971007067522) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (80519942419729421689200976568972252334932998102551340563449152122457050018236776561573872241213581212069733429893225453967567421640695 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (781507208079493100788677302479638189181985168244605328410155299234263955020729552171784817144943737633757454965380204612108394880370238140481098995533348864 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (42982896444372120543377251636380100405009184253453293062558541457884517526140125369448164942971905569856660023095911253665961718420363097726460444754334187520 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-10007633502358273382585214998307736172708944679148447341654940082144062157261118007073092694233526417959319850327476425728017388564184 : Int) * 781507208079493100788677302479638189181985168244605328410155299234263955020729552171784817144943737633757454965380204612108394880370238140481098995533348864 - (318090774571131703681496071239496418745212724714226402636172394066783242368185853927697719883005554311934306760820312089736095254681000213567 : Int) * 80519942419729421689200976568972252334932998102551340563449152122457050018236776561573872241213581212069733429893225453967567421640695) * (42982896444372120543377251636380100405009184253453293062558541457884517526140125369448164942971905569856660023095911253665961718420363097726460444754334187520 : Int) = (-5342242698619923383549132603347142116635552057506939124881877052524304750872923269594635244497581550902849556727471755404336725763967593632103724853629628809 : Int) * 80519942419729421689200976568972252334932998102551340563449152122457050018236776561573872241213581212069733429893225453967567421640695 * 781507208079493100788677302479638189181985168244605328410155299234263955020729552171784817144943737633757454965380204612108394880370238140481098995533348864 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G027082E0LogY * q11EdgeS005G027082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS005G027082E0LogY) * q11EdgeS005G027082E0LogP6) / ((1 : Rat) - (q11EdgeS005G027082E0LogY ^ 2))))) = N3.frac (-5342242698619923383549132603347142116635552057506939124881877052524304750872923269594635244497581550902849556727471755404336725763967593632103724853629628809) (42982896444372120543377251636380100405009184253453293062558541457884517526140125369448164942971905569856660023095911253665961718420363097726460444754334187520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (-1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G027082E0LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (42982896444372120543377251636380100405009184253453293062558541457884517526140125369448164942971905569856660023095911253665961718420363097726460444754334187520 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (4099168438374721578920102275503168144703787255616502100234846254147006752599728142685715193078222805963197710332480550161930248109852132580419582820352000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-5342242698619923383549132603347142116635552057506939124881877052524304750872923269594635244497581550902849556727471755404336725763967593632103724853629628809 : Int) * 500000000000000000000 + (-346573590279972654709 : Int) * 42982896444372120543377251636380100405009184253453293062558541457884517526140125369448164942971905569856660023095911253665961718420363097726460444754334187520) * (4099168438374721578920102275503168144703787255616502100234846254147006752599728142685715193078222805963197710332480550161930248109852132580419582820352000000000000000000000 : Int) = (-3350803011068015752605146533360344274398787321436812330898244015492956368174691623321558507358015346410750431513748418898929005250897555411596050116061594937322878382440761 : Int) * 42982896444372120543377251636380100405009184253453293062558541457884517526140125369448164942971905569856660023095911253665961718420363097726460444754334187520 * 500000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G027082E0LogY * q11EdgeS005G027082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS005G027082E0LogY) * q11EdgeS005G027082E0LogP6) / ((1 : Rat) - (q11EdgeS005G027082E0LogY ^ 2))))) + ((q11EdgeS005G027082E0LogK : Rat) * L2.hi)) = N3.frac (-3350803011068015752605146533360344274398787321436812330898244015492956368174691623321558507358015346410750431513748418898929005250897555411596050116061594937322878382440761) (4099168438374721578920102275503168144703787255616502100234846254147006752599728142685715193078222805963197710332480550161930248109852132580419582820352000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (80519942419729421689200976568972252334932998102551340563449152122457050018236776561573872241213581212069733429893225453967567421640695 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (781507208079493100788677302479638189181985168244605328410155299234263955020729552171784817144943737633757454965380204612108394880370238140481098995533348864 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (42982896444372120543377251636380100405009184253453293062558541457884517526140125369448164942971905569856660023095911253665961718420363097726460444754334187520 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-10007633502358273382585214998307736172708944679148447341654940082144062157261118007073092694233526417959319850327476425728017388564184 : Int) * 781507208079493100788677302479638189181985168244605328410155299234263955020729552171784817144943737633757454965380204612108394880370238140481098995533348864 + (318090774571131703681496071239496418745212724714226402636172394066783242368185853927697719883005554311934306760820312089736095254681000213567 : Int) * 80519942419729421689200976568972252334932998102551340563449152122457050018236776561573872241213581212069733429893225453967567421640695) * (42982896444372120543377251636380100405009184253453293062558541457884517526140125369448164942971905569856660023095911253665961718420363097726460444754334187520 : Int) = (-5342242698619888393563929778859737152067715712900877151482158487620014771909575923437974744053649504153662426116497442630593035529637722661625709943606136439 : Int) * 80519942419729421689200976568972252334932998102551340563449152122457050018236776561573872241213581212069733429893225453967567421640695 * 781507208079493100788677302479638189181985168244605328410155299234263955020729552171784817144943737633757454965380204612108394880370238140481098995533348864 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G027082E0LogY * q11EdgeS005G027082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS005G027082E0LogY) * q11EdgeS005G027082E0LogP6) / ((1 : Rat) - (q11EdgeS005G027082E0LogY ^ 2))))) = N3.frac (-5342242698619888393563929778859737152067715712900877151482158487620014771909575923437974744053649504153662426116497442630593035529637722661625709943606136439) (42982896444372120543377251636380100405009184253453293062558541457884517526140125369448164942971905569856660023095911253665961718420363097726460444754334187520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (42982896444372120543377251636380100405009184253453293062558541457884517526140125369448164942971905569856660023095911253665961718420363097726460444754334187520 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (971007067522 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (42982896444372120543377251636380100405009184253453293062558541457884517526140125369448164942971905569856660023095911253665961718420363097726460444754334187520 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-5342242698619888393563929778859737152067715712900877151482158487620014771909575923437974744053649504153662426116497442630593035529637722661625709943606136439 : Int) * 971007067522 + (1 : Int) * 42982896444372120543377251636380100405009184253453293062558541457884517526140125369448164942971905569856660023095911253665961718420363097726460444754334187520) * (42982896444372120543377251636380100405009184253453293062558541457884517526140125369448164942971905569856660023095911253665961718420363097726460444754334187520 : Int) = (-5342242698575622087084756534530250909413635954550797552736342415699250314779991025262875459712347857873458323120416860799830883581254304354986115999579164279 : Int) * 42982896444372120543377251636380100405009184253453293062558541457884517526140125369448164942971905569856660023095911253665961718420363097726460444754334187520 * 971007067522 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G027082E0LogY * q11EdgeS005G027082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS005G027082E0LogY) * q11EdgeS005G027082E0LogP6) / ((1 : Rat) - (q11EdgeS005G027082E0LogY ^ 2))))) + ((q11EdgeS005G027082E0LogUp - q11EdgeS005G027082E0LogDown) / q11EdgeS005G027082E0LogDown)) = N3.frac (-5342242698575622087084756534530250909413635954550797552736342415699250314779991025262875459712347857873458323120416860799830883581254304354986115999579164279) (42982896444372120543377251636380100405009184253453293062558541457884517526140125369448164942971905569856660023095911253665961718420363097726460444754334187520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (-1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G027082E0LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (42982896444372120543377251636380100405009184253453293062558541457884517526140125369448164942971905569856660023095911253665961718420363097726460444754334187520 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (4099168438374721578920102275503168144703787255616502100234846254147006752599728142685715193078222805963197710332480550161930248109852132580419582820352000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-5342242698575622087084756534530250909413635954550797552736342415699250314779991025262875459712347857873458323120416860799830883581254304354986115999579164279 : Int) * 1000000000000000000000 + (-693147180559945309417 : Int) * 42982896444372120543377251636380100405009184253453293062558541457884517526140125369448164942971905569856660023095911253665961718420363097726460444754334187520) * (4099168438374721578920102275503168144703787255616502100234846254147006752599728142685715193078222805963197710332480550161930248109852132580419582820352000000000000000000000 : Int) = (-3350803011063790851738889918173532509894803503898310431889441237146083301353069653546392539196301382101168732280690748289038782491096720705214865483524627886033657530089159 : Int) * 42982896444372120543377251636380100405009184253453293062558541457884517526140125369448164942971905569856660023095911253665961718420363097726460444754334187520 * 1000000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G027082E0LogY * q11EdgeS005G027082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS005G027082E0LogY) * q11EdgeS005G027082E0LogP6) / ((1 : Rat) - (q11EdgeS005G027082E0LogY ^ 2))))) + ((q11EdgeS005G027082E0LogUp - q11EdgeS005G027082E0LogDown) / q11EdgeS005G027082E0LogDown)) + ((q11EdgeS005G027082E0LogK : Rat) * L2.lo)) = N3.frac (-3350803011063790851738889918173532509894803503898310431889441237146083301353069653546392539196301382101168732280690748289038782491096720705214865483524627886033657530089159) (4099168438374721578920102275503168144703787255616502100234846254147006752599728142685715193078222805963197710332480550161930248109852132580419582820352000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (4099168438374721578920102275503168144703787255616502100234846254147006752599728142685715193078222805963197710332480550161930248109852132580419582820352000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (-898779088599 : Int) * 4099168438374721578920102275503168144703787255616502100234846254147006752599728142685715193078222805963197710332480550161930248109852132580419582820352000000000000000000000 ≤ (-3350803011068015752605146533360344274398787321436812330898244015492956368174691623321558507358015346410750431513748418898929005250897555411596050116061594937322878382440761 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (-3350803011068015752605146533360344274398787321436812330898244015492956368174691623321558507358015346410750431513748418898929005250897555411596050116061594937322878382440761 : Int) * 1099511627776 < ((-898779088599 : Int)+1) * 4099168438374721578920102275503168144703787255616502100234846254147006752599728142685715193078222805963197710332480550161930248109852132580419582820352000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G027082E0LogY * q11EdgeS005G027082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS005G027082E0LogY) * q11EdgeS005G027082E0LogP6) / ((1 : Rat) - (q11EdgeS005G027082E0LogY ^ 2))))) + ((q11EdgeS005G027082E0LogK : Rat) * L2.hi))) = N3.frac (-898779088599) 1099511627776 := root129_rdn_cert (-898779088599 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (4099168438374721578920102275503168144703787255616502100234846254147006752599728142685715193078222805963197710332480550161930248109852132580419582820352000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((-898779088597 : Int)-1) * 4099168438374721578920102275503168144703787255616502100234846254147006752599728142685715193078222805963197710332480550161930248109852132580419582820352000000000000000000000 < (-3350803011063790851738889918173532509894803503898310431889441237146083301353069653546392539196301382101168732280690748289038782491096720705214865483524627886033657530089159 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (-3350803011063790851738889918173532509894803503898310431889441237146083301353069653546392539196301382101168732280690748289038782491096720705214865483524627886033657530089159 : Int) * 1099511627776 ≤ (-898779088597 : Int) * 4099168438374721578920102275503168144703787255616502100234846254147006752599728142685715193078222805963197710332480550161930248109852132580419582820352000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G027082E0LogY * q11EdgeS005G027082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS005G027082E0LogY) * q11EdgeS005G027082E0LogP6) / ((1 : Rat) - (q11EdgeS005G027082E0LogY ^ 2))))) + ((q11EdgeS005G027082E0LogUp - q11EdgeS005G027082E0LogDown) / q11EdgeS005G027082E0LogDown)) + ((q11EdgeS005G027082E0LogK : Rat) * L2.lo))) = N3.frac (-898779088597) 1099511627776 := root129_rup_cert (-898779088597 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G027082E0LogPositive.lo = N3.frac (-898779088599) (1099511627776) := by simp only [q11EdgeS005G027082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G027082E0LogPositive.hi = N3.frac (-898779088597) (1099511627776) := by simp only [q11EdgeS005G027082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (-898779088599 : Int) * 1099511627776 = (-898779088599 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G027082E0LogY * q11EdgeS005G027082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS005G027082E0LogY) * q11EdgeS005G027082E0LogP6) / ((1 : Rat) - (q11EdgeS005G027082E0LogY ^ 2))))) + ((q11EdgeS005G027082E0LogK : Rat) * L2.hi))) = q11EdgeS005G027082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (-898779088597 : Int) * 1099511627776 = (-898779088597 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G027082E0LogY * q11EdgeS005G027082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS005G027082E0LogY) * q11EdgeS005G027082E0LogP6) / ((1 : Rat) - (q11EdgeS005G027082E0LogY ^ 2))))) + ((q11EdgeS005G027082E0LogUp - q11EdgeS005G027082E0LogDown) / q11EdgeS005G027082E0LogDown)) + ((q11EdgeS005G027082E0LogK : Rat) * L2.lo))) = q11EdgeS005G027082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G027082E0LogValue : QI := ⟨((-898779088599 : Rat) / 1099511627776), ((-898779088597 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G027082E0LogValue_exact : logI q11EdgeS005G027082E0LogArgument = q11EdgeS005G027082E0LogValue := by
  refine q11LogI082_exact q11EdgeS005G027082E0LogArgument q11EdgeS005G027082E0LogK q11EdgeS005G027082E0LogPositive q11EdgeS005G027082E0LogValue q11EdgeS005G027082E0LogK_exact q11EdgeS005G027082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G027082E0LogArgument = N3.frac (82937435286761492190877714693594313535920321) (187827004613660638359783856482271908025000000) := by simp only [q11EdgeS005G027082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (187827004613660638359783856482271908025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 187827004613660638359783856482271908025000000 < (82937435286761492190877714693594313535920321 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G027082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G027082E0LogPositive.lo = N3.frac (-898779088599) (1099511627776) := by simp only [q11EdgeS005G027082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G027082E0LogPositive.hi = N3.frac (-898779088597) (1099511627776) := by simp only [q11EdgeS005G027082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G027082E0LogValue.lo = N3.frac (-898779088599) (1099511627776) := by simp only [q11EdgeS005G027082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G027082E0LogValue.hi = N3.frac (-898779088597) (1099511627776) := by simp only [q11EdgeS005G027082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-898779088599 : Int) * 1099511627776 = (-898779088599 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G027082E0LogPositive.lo = q11EdgeS005G027082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-898779088597 : Int) * 1099511627776 = (-898779088597 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G027082E0LogPositive.hi = q11EdgeS005G027082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G027082E0AtanMagnitude : Rat := ((1137259111712085195361 : Rat) / 9035711206075000000000)
def q11EdgeS005G027082E0AtanReduced : Rat := ((1137259111712085195361 : Rat) / 9035711206075000000000)
def q11EdgeS005G027082E0AtanRatio : Rat := ((-4486674759226659218556 : Rat) / 37280103936012085195361)
def q11EdgeS005G027082E0AtanDown : Rat := ((-66163322349 : Rat) / 549755813888)
def q11EdgeS005G027082E0AtanUp : Rat := ((-132326644697 : Rat) / 1099511627776)
def q11EdgeS005G027082E0AtanIndex : Nat := 1
theorem q11EdgeS005G027082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G027082E0AtanArgument = q11EdgeS005G027082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS005G027082E0AtanArgument = N3.frac (1137259111712085195361) (9035711206075000000000) := by simp only [q11EdgeS005G027082E0AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (9035711206075000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 9035711206075000000000 ≤ (1137259111712085195361 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G027082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G027082E0AtanMagnitude = N3.frac (1137259111712085195361) (9035711206075000000000) := by simp only [q11EdgeS005G027082E0AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (9035711206075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (9035711206075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1137259111712085195361 : Int) * 9035711206075000000000 = (1137259111712085195361 : Int) * 9035711206075000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G027082E0AtanArgument = q11EdgeS005G027082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G027082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS005G027082E0AtanMagnitude = q11EdgeS005G027082E0AtanReduced := by
  have hBridge1 : q11EdgeS005G027082E0AtanMagnitude = N3.frac (1137259111712085195361) (9035711206075000000000) := by simp only [q11EdgeS005G027082E0AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (9035711206075000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (1137259111712085195361 : Int) * 1 ≤ (1 : Int) * 9035711206075000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G027082E0AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G027082E0AtanReduced = N3.frac (1137259111712085195361) (9035711206075000000000) := by simp only [q11EdgeS005G027082E0AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (9035711206075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (9035711206075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1137259111712085195361 : Int) * 9035711206075000000000 = (1137259111712085195361 : Int) * 9035711206075000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G027082E0AtanMagnitude = q11EdgeS005G027082E0AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G027082E0AtanIndex_exact : atIdx q11EdgeS005G027082E0AtanReduced = q11EdgeS005G027082E0AtanIndex := by
  have hBridge1 : q11EdgeS005G027082E0AtanReduced = N3.frac (1137259111712085195361) (9035711206075000000000) := by simp only [q11EdgeS005G027082E0AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (9035711206075000000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 9035711206075000000000 ≤ (1137259111712085195361 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G027082E0AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (9035711206075000000000 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (1137259111712085195361 : Int) * 8 < (3 : Int) * 9035711206075000000000 := by decide +kernel
  have hBridge25 : q11EdgeS005G027082E0AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G027082E0AtanIndex]
theorem q11EdgeS005G027082E0AtanRatio_exact : (q11EdgeS005G027082E0AtanReduced - (q11EdgeS005G027082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS005G027082E0AtanReduced * ((q11EdgeS005G027082E0AtanIndex : Rat) / 4)) = q11EdgeS005G027082E0AtanRatio := by
  have hBridge1 : q11EdgeS005G027082E0AtanReduced = N3.frac (1137259111712085195361) (9035711206075000000000) := by simp only [q11EdgeS005G027082E0AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G027082E0AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G027082E0AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G027082E0AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G027082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (9035711206075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9035711206075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((1137259111712085195361 : Int) * 4 - (1 : Int) * 9035711206075000000000) * (9035711206075000000000 : Int) = (-1121668689806664804639 : Int) * 9035711206075000000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G027082E0AtanReduced - ((q11EdgeS005G027082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (-1121668689806664804639) (9035711206075000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (9035711206075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (36142844824300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1137259111712085195361 : Int) * (1 : Int) * (36142844824300000000000 : Int) = (1137259111712085195361 : Int) * 9035711206075000000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G027082E0AtanReduced * ((q11EdgeS005G027082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (1137259111712085195361) (36142844824300000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (36142844824300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (36142844824300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 36142844824300000000000 + (1137259111712085195361 : Int) * 1) * (36142844824300000000000 : Int) = (37280103936012085195361 : Int) * 1 * 36142844824300000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G027082E0AtanReduced * ((q11EdgeS005G027082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (37280103936012085195361) (36142844824300000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (9035711206075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (36142844824300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (37280103936012085195361 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (37280103936012085195361 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-1121668689806664804639 : Int) * 36142844824300000000000 * (37280103936012085195361 : Int) = (-4486674759226659218556 : Int) * 9035711206075000000000 * (37280103936012085195361 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G027082E0AtanReduced - ((q11EdgeS005G027082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G027082E0AtanReduced * ((q11EdgeS005G027082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-4486674759226659218556) (37280103936012085195361) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G027082E0AtanRatio = N3.frac (-4486674759226659218556) (37280103936012085195361) := by simp only [q11EdgeS005G027082E0AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (37280103936012085195361 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (37280103936012085195361 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-4486674759226659218556 : Int) * 37280103936012085195361 = (-4486674759226659218556 : Int) * 37280103936012085195361 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G027082E0AtanReduced - ((q11EdgeS005G027082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G027082E0AtanReduced * ((q11EdgeS005G027082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G027082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G027082E0AtanDown_exact : rdn q11EdgeS005G027082E0AtanRatio = q11EdgeS005G027082E0AtanDown := by
  have hBridge1 : q11EdgeS005G027082E0AtanRatio = N3.frac (-4486674759226659218556) (37280103936012085195361) := by simp only [q11EdgeS005G027082E0AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (37280103936012085195361 : Nat) := by decide +kernel
  have hInt3 : (-132326644698 : Int) * 37280103936012085195361 ≤ (-4486674759226659218556 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-4486674759226659218556 : Int) * 1099511627776 < ((-132326644698 : Int)+1) * 37280103936012085195361 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G027082E0AtanRatio) = N3.frac (-132326644698) 1099511627776 := root129_rdn_cert (-132326644698 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G027082E0AtanDown = N3.frac (-66163322349) (549755813888) := by simp only [q11EdgeS005G027082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-132326644698 : Int) * 549755813888 = (-66163322349 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G027082E0AtanRatio) = q11EdgeS005G027082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G027082E0AtanUp_exact : rup q11EdgeS005G027082E0AtanRatio = q11EdgeS005G027082E0AtanUp := by
  have hBridge1 : q11EdgeS005G027082E0AtanRatio = N3.frac (-4486674759226659218556) (37280103936012085195361) := by simp only [q11EdgeS005G027082E0AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (37280103936012085195361 : Nat) := by decide +kernel
  have hInt3 : ((-132326644697 : Int)-1) * 37280103936012085195361 < (-4486674759226659218556 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-4486674759226659218556 : Int) * 1099511627776 ≤ (-132326644697 : Int) * 37280103936012085195361 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G027082E0AtanRatio) = N3.frac (-132326644697) 1099511627776 := root129_rup_cert (-132326644697 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G027082E0AtanUp = N3.frac (-132326644697) (1099511627776) := by simp only [q11EdgeS005G027082E0AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-132326644697 : Int) * 1099511627776 = (-132326644697 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G027082E0AtanRatio) = q11EdgeS005G027082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G027082E0AtanH0 : Rat := ((966218344243531893418397590182331643391562326461163575715070058094375330606998656620146789200770562842452591194609022533 : Rat) / (385 * 2 ^ 390))
def q11EdgeS005G027082E0AtanH1 : Rat := ((3184693065398464128786338648823498100404854294137920557780127015749233371967419184128277362397321 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS005G027082E0AtanH2 : Rat := ((2103990093964230658742507815464802498280970947235244290590718548217101813 : Rat) / (385 * 2 ^ 234))
def q11EdgeS005G027082E0AtanH3 : Rat := ((993597142404043482409624035056414602778805572471 : Rat) / (77 * 2 ^ 156))
def q11EdgeS005G027082E0AtanH4 : Rat := ((3285147736921911084541775 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G027082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G027082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G027082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G027082E0AtanP1 : Rat := ((4377585224257682877801 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G027082E0AtanP2 : Rat := ((19163252395639187692745310890359805098595601 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G027082E0AtanP3 : Rat := ((83888770535870752104459738256441959923508306255143211009199153401 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G027082E0AtanP4 : Rat := ((367230242378971066193120766995971308895009310063800024705736893971765170156702536551201 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G027082E0AtanP5 : Rat := ((1607581682938751293362303412831067490215390791727020193826596276362403063108810446455614968801253863262789001 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G027082E0AtanP6 : Rat := ((7037325822019976833193540874709062186062092526787421350598978263973154261063122847922718952698084390068021486510045645295129866801 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G027082E0AtanH6_exact : hsum (-q11EdgeS005G027082E0AtanDown ^ 2) 6 0 = q11EdgeS005G027082E0AtanH6 := by
  have hBridge1 : q11EdgeS005G027082E0AtanDown = N3.frac (-66163322349) (549755813888) := by simp only [q11EdgeS005G027082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-66163322349 : Int) * (-66163322349 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4377585224257682877801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G027082E0AtanDown * q11EdgeS005G027082E0AtanDown) = N3.frac (4377585224257682877801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082E0AtanDown ^ 2) = (q11EdgeS005G027082E0AtanDown * q11EdgeS005G027082E0AtanDown) := pow_two q11EdgeS005G027082E0AtanDown
  have hBridge8 : (q11EdgeS005G027082E0AtanDown ^ 2) = N3.frac (4377585224257682877801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G027082E0AtanDown ^ 2)) = N3.frac (-4377585224257682877801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4377585224257682877801) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G027082E0AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G027082E0AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G027082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G027082E0AtanH5_exact : hsum (-q11EdgeS005G027082E0AtanDown ^ 2) 5 1 = q11EdgeS005G027082E0AtanH5 := by
  have hBridge1 : q11EdgeS005G027082E0AtanDown = N3.frac (-66163322349) (549755813888) := by simp only [q11EdgeS005G027082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-66163322349 : Int) * (-66163322349 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4377585224257682877801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G027082E0AtanDown * q11EdgeS005G027082E0AtanDown) = N3.frac (4377585224257682877801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082E0AtanDown ^ 2) = (q11EdgeS005G027082E0AtanDown * q11EdgeS005G027082E0AtanDown) := pow_two q11EdgeS005G027082E0AtanDown
  have hBridge8 : (q11EdgeS005G027082E0AtanDown ^ 2) = N3.frac (4377585224257682877801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G027082E0AtanDown ^ 2)) = N3.frac (-4377585224257682877801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4377585224257682877801) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G027082E0AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G027082E0AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G027082E0AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G027082E0AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-4377585224257682877801 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G027082E0AtanDown ^ 2)) * q11EdgeS005G027082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G027082E0AtanDown ^ 2)) * q11EdgeS005G027082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G027082E0AtanDown ^ 2)) * q11EdgeS005G027082E0AtanH6)) = q11EdgeS005G027082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G027082E0AtanDown ^ 2) 5 0 q11EdgeS005G027082E0AtanH6 q11EdgeS005G027082E0AtanH5 q11EdgeS005G027082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_fcab91f3681e8336 : q11EdgeS005G027082E0AtanH4 = N3.frac (3285147736921911084541775) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G027082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082E0AtanH4_exact : hsum (-q11EdgeS005G027082E0AtanDown ^ 2) 4 2 = q11EdgeS005G027082E0AtanH4 := by
  have hBridge1 : q11EdgeS005G027082E0AtanDown = N3.frac (-66163322349) (549755813888) := by simp only [q11EdgeS005G027082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-66163322349 : Int) * (-66163322349 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4377585224257682877801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G027082E0AtanDown * q11EdgeS005G027082E0AtanDown) = N3.frac (4377585224257682877801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082E0AtanDown ^ 2) = (q11EdgeS005G027082E0AtanDown * q11EdgeS005G027082E0AtanDown) := pow_two q11EdgeS005G027082E0AtanDown
  have hBridge8 : (q11EdgeS005G027082E0AtanDown ^ 2) = N3.frac (4377585224257682877801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G027082E0AtanDown ^ 2)) = N3.frac (-4377585224257682877801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4377585224257682877801) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G027082E0AtanH4 = N3.frac (3285147736921911084541775) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_fcab91f3681e8336
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G027082E0AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G027082E0AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4377585224257682877801 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-4377585224257682877801 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G027082E0AtanDown ^ 2)) * q11EdgeS005G027082E0AtanH5) = N3.frac (-4377585224257682877801) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-4377585224257682877801 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3285147736921911084541775 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G027082E0AtanDown ^ 2)) * q11EdgeS005G027082E0AtanH5)) = N3.frac (3285147736921911084541775) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3285147736921911084541775 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3285147736921911084541775 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G027082E0AtanDown ^ 2)) * q11EdgeS005G027082E0AtanH5)) = q11EdgeS005G027082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G027082E0AtanDown ^ 2) 4 1 q11EdgeS005G027082E0AtanH5 q11EdgeS005G027082E0AtanH4 q11EdgeS005G027082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_9ebc88e6545d98ab : q11EdgeS005G027082E0AtanH3 = N3.frac (993597142404043482409624035056414602778805572471) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G027082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082E0AtanH3_exact : hsum (-q11EdgeS005G027082E0AtanDown ^ 2) 3 3 = q11EdgeS005G027082E0AtanH3 := by
  have hBridge1 : q11EdgeS005G027082E0AtanDown = N3.frac (-66163322349) (549755813888) := by simp only [q11EdgeS005G027082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-66163322349 : Int) * (-66163322349 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4377585224257682877801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G027082E0AtanDown * q11EdgeS005G027082E0AtanDown) = N3.frac (4377585224257682877801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082E0AtanDown ^ 2) = (q11EdgeS005G027082E0AtanDown * q11EdgeS005G027082E0AtanDown) := pow_two q11EdgeS005G027082E0AtanDown
  have hBridge8 : (q11EdgeS005G027082E0AtanDown ^ 2) = N3.frac (4377585224257682877801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G027082E0AtanDown ^ 2)) = N3.frac (-4377585224257682877801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4377585224257682877801) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G027082E0AtanH3 = N3.frac (993597142404043482409624035056414602778805572471) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9ebc88e6545d98ab
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G027082E0AtanH4 = N3.frac (3285147736921911084541775) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_fcab91f3681e8336
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4377585224257682877801 : Int) * (3285147736921911084541775 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-1597890465850324836487041062289996176378292975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G027082E0AtanDown ^ 2)) * q11EdgeS005G027082E0AtanH4) = N3.frac (-1597890465850324836487041062289996176378292975) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-1597890465850324836487041062289996176378292975 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (993597142404043482409624035056414602778805572471 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G027082E0AtanDown ^ 2)) * q11EdgeS005G027082E0AtanH4)) = N3.frac (993597142404043482409624035056414602778805572471) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (993597142404043482409624035056414602778805572471 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (993597142404043482409624035056414602778805572471 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G027082E0AtanDown ^ 2)) * q11EdgeS005G027082E0AtanH4)) = q11EdgeS005G027082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G027082E0AtanDown ^ 2) 3 2 q11EdgeS005G027082E0AtanH4 q11EdgeS005G027082E0AtanH3 q11EdgeS005G027082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_37aed8590657decd : q11EdgeS005G027082E0AtanH2 = N3.frac (2103990093964230658742507815464802498280970947235244290590718548217101813) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G027082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082E0AtanH2_exact : hsum (-q11EdgeS005G027082E0AtanDown ^ 2) 2 4 = q11EdgeS005G027082E0AtanH2 := by
  have hBridge1 : q11EdgeS005G027082E0AtanDown = N3.frac (-66163322349) (549755813888) := by simp only [q11EdgeS005G027082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-66163322349 : Int) * (-66163322349 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4377585224257682877801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G027082E0AtanDown * q11EdgeS005G027082E0AtanDown) = N3.frac (4377585224257682877801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082E0AtanDown ^ 2) = (q11EdgeS005G027082E0AtanDown * q11EdgeS005G027082E0AtanDown) := pow_two q11EdgeS005G027082E0AtanDown
  have hBridge8 : (q11EdgeS005G027082E0AtanDown ^ 2) = N3.frac (4377585224257682877801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G027082E0AtanDown ^ 2)) = N3.frac (-4377585224257682877801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4377585224257682877801) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G027082E0AtanH2 = N3.frac (2103990093964230658742507815464802498280970947235244290590718548217101813) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_37aed8590657decd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G027082E0AtanH3 = N3.frac (993597142404043482409624035056414602778805572471) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9ebc88e6545d98ab
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-4377585224257682877801 : Int) * (993597142404043482409624035056414602778805572471 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-4349556169452597557479398023304268214794123238646953679867782542616271 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G027082E0AtanDown ^ 2)) * q11EdgeS005G027082E0AtanH3) = N3.frac (-4349556169452597557479398023304268214794123238646953679867782542616271) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-4349556169452597557479398023304268214794123238646953679867782542616271 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2103990093964230658742507815464802498280970947235244290590718548217101813 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G027082E0AtanDown ^ 2)) * q11EdgeS005G027082E0AtanH3)) = N3.frac (2103990093964230658742507815464802498280970947235244290590718548217101813) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2103990093964230658742507815464802498280970947235244290590718548217101813 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2103990093964230658742507815464802498280970947235244290590718548217101813 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G027082E0AtanDown ^ 2)) * q11EdgeS005G027082E0AtanH3)) = q11EdgeS005G027082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G027082E0AtanDown ^ 2) 2 3 q11EdgeS005G027082E0AtanH3 q11EdgeS005G027082E0AtanH2 q11EdgeS005G027082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ddf7f3637bf8335f : q11EdgeS005G027082E0AtanH1 = N3.frac (3184693065398464128786338648823498100404854294137920557780127015749233371967419184128277362397321) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G027082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082E0AtanH1_exact : hsum (-q11EdgeS005G027082E0AtanDown ^ 2) 1 5 = q11EdgeS005G027082E0AtanH1 := by
  have hBridge1 : q11EdgeS005G027082E0AtanDown = N3.frac (-66163322349) (549755813888) := by simp only [q11EdgeS005G027082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-66163322349 : Int) * (-66163322349 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4377585224257682877801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G027082E0AtanDown * q11EdgeS005G027082E0AtanDown) = N3.frac (4377585224257682877801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082E0AtanDown ^ 2) = (q11EdgeS005G027082E0AtanDown * q11EdgeS005G027082E0AtanDown) := pow_two q11EdgeS005G027082E0AtanDown
  have hBridge8 : (q11EdgeS005G027082E0AtanDown ^ 2) = N3.frac (4377585224257682877801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G027082E0AtanDown ^ 2)) = N3.frac (-4377585224257682877801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4377585224257682877801) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G027082E0AtanH1 = N3.frac (3184693065398464128786338648823498100404854294137920557780127015749233371967419184128277362397321) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ddf7f3637bf8335f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G027082E0AtanH2 = N3.frac (2103990093964230658742507815464802498280970947235244290590718548217101813) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_37aed8590657decd
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-4377585224257682877801 : Int) * (2103990093964230658742507815464802498280970947235244290590718548217101813 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-9210395947322349938516487990184961482289767979171424007680342421550587502457422684897654553213 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G027082E0AtanDown ^ 2)) * q11EdgeS005G027082E0AtanH2) = N3.frac (-9210395947322349938516487990184961482289767979171424007680342421550587502457422684897654553213) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-9210395947322349938516487990184961482289767979171424007680342421550587502457422684897654553213 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3184693065398464128786338648823498100404854294137920557780127015749233371967419184128277362397321 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G027082E0AtanDown ^ 2)) * q11EdgeS005G027082E0AtanH2)) = N3.frac (3184693065398464128786338648823498100404854294137920557780127015749233371967419184128277362397321) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3184693065398464128786338648823498100404854294137920557780127015749233371967419184128277362397321 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3184693065398464128786338648823498100404854294137920557780127015749233371967419184128277362397321 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G027082E0AtanDown ^ 2)) * q11EdgeS005G027082E0AtanH2)) = q11EdgeS005G027082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G027082E0AtanDown ^ 2) 1 4 q11EdgeS005G027082E0AtanH2 q11EdgeS005G027082E0AtanH1 q11EdgeS005G027082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_1dda8b77eab9c393 : q11EdgeS005G027082E0AtanH0 = N3.frac (966218344243531893418397590182331643391562326461163575715070058094375330606998656620146789200770562842452591194609022533) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G027082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082E0AtanH0_exact : hsum (-q11EdgeS005G027082E0AtanDown ^ 2) 0 6 = q11EdgeS005G027082E0AtanH0 := by
  have hBridge1 : q11EdgeS005G027082E0AtanDown = N3.frac (-66163322349) (549755813888) := by simp only [q11EdgeS005G027082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-66163322349 : Int) * (-66163322349 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4377585224257682877801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G027082E0AtanDown * q11EdgeS005G027082E0AtanDown) = N3.frac (4377585224257682877801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082E0AtanDown ^ 2) = (q11EdgeS005G027082E0AtanDown * q11EdgeS005G027082E0AtanDown) := pow_two q11EdgeS005G027082E0AtanDown
  have hBridge8 : (q11EdgeS005G027082E0AtanDown ^ 2) = N3.frac (4377585224257682877801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G027082E0AtanDown ^ 2)) = N3.frac (-4377585224257682877801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4377585224257682877801) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G027082E0AtanH0 = N3.frac (966218344243531893418397590182331643391562326461163575715070058094375330606998656620146789200770562842452591194609022533) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_1dda8b77eab9c393
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G027082E0AtanH1 = N3.frac (3184693065398464128786338648823498100404854294137920557780127015749233371967419184128277362397321) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ddf7f3637bf8335f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-4377585224257682877801 : Int) * (3184693065398464128786338648823498100404854294137920557780127015749233371967419184128277362397321 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-4647088435628074372157957885207000765602449163105030183175891386239253842692612845100731319593758547022722486550923707 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G027082E0AtanDown ^ 2)) * q11EdgeS005G027082E0AtanH1) = N3.frac (-4647088435628074372157957885207000765602449163105030183175891386239253842692612845100731319593758547022722486550923707) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-4647088435628074372157957885207000765602449163105030183175891386239253842692612845100731319593758547022722486550923707 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (966218344243531893418397590182331643391562326461163575715070058094375330606998656620146789200770562842452591194609022533 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G027082E0AtanDown ^ 2)) * q11EdgeS005G027082E0AtanH1)) = N3.frac (966218344243531893418397590182331643391562326461163575715070058094375330606998656620146789200770562842452591194609022533) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (966218344243531893418397590182331643391562326461163575715070058094375330606998656620146789200770562842452591194609022533 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (966218344243531893418397590182331643391562326461163575715070058094375330606998656620146789200770562842452591194609022533 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G027082E0AtanDown ^ 2)) * q11EdgeS005G027082E0AtanH1)) = q11EdgeS005G027082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G027082E0AtanDown ^ 2) 0 5 q11EdgeS005G027082E0AtanH1 q11EdgeS005G027082E0AtanH0 q11EdgeS005G027082E0AtanH1_exact hBridge33
theorem q11EdgeS005G027082E0AtanP0_exact : (q11EdgeS005G027082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G027082E0AtanP0 := by
  have hBridge1 : q11EdgeS005G027082E0AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G027082E0AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G027082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_9aed9f70c116aa26 : q11EdgeS005G027082E0AtanP1 = N3.frac (4377585224257682877801) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G027082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082E0AtanP1_exact : (q11EdgeS005G027082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G027082E0AtanP1 := by
  have hBridge1 : q11EdgeS005G027082E0AtanP1 = N3.frac (4377585224257682877801) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_9aed9f70c116aa26
  have hBridge2 : q11EdgeS005G027082E0AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G027082E0AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G027082E0AtanDown = N3.frac (-66163322349) (549755813888) := by simp only [q11EdgeS005G027082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-66163322349 : Int) * (-66163322349 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4377585224257682877801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G027082E0AtanDown * q11EdgeS005G027082E0AtanDown) = N3.frac (4377585224257682877801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082E0AtanDown ^ 2) = (q11EdgeS005G027082E0AtanDown * q11EdgeS005G027082E0AtanDown) := pow_two q11EdgeS005G027082E0AtanDown
  have hBridge10 : (q11EdgeS005G027082E0AtanDown ^ 2) = N3.frac (4377585224257682877801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4377585224257682877801 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4377585224257682877801 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G027082E0AtanP0 * (q11EdgeS005G027082E0AtanDown ^ 2)) = N3.frac (4377585224257682877801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4377585224257682877801 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (4377585224257682877801 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G027082E0AtanP0 * (q11EdgeS005G027082E0AtanDown ^ 2)) = q11EdgeS005G027082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082E0AtanDown ^ 2) 0 q11EdgeS005G027082E0AtanP0 q11EdgeS005G027082E0AtanP1 q11EdgeS005G027082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_67d47d9268b275b5 : q11EdgeS005G027082E0AtanP2 = N3.frac (19163252395639187692745310890359805098595601) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G027082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082E0AtanP2_exact : (q11EdgeS005G027082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G027082E0AtanP2 := by
  have hBridge1 : q11EdgeS005G027082E0AtanP2 = N3.frac (19163252395639187692745310890359805098595601) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_67d47d9268b275b5
  have hBridge2 : q11EdgeS005G027082E0AtanP1 = N3.frac (4377585224257682877801) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_9aed9f70c116aa26
  have hBridge3 : q11EdgeS005G027082E0AtanDown = N3.frac (-66163322349) (549755813888) := by simp only [q11EdgeS005G027082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-66163322349 : Int) * (-66163322349 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4377585224257682877801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G027082E0AtanDown * q11EdgeS005G027082E0AtanDown) = N3.frac (4377585224257682877801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082E0AtanDown ^ 2) = (q11EdgeS005G027082E0AtanDown * q11EdgeS005G027082E0AtanDown) := pow_two q11EdgeS005G027082E0AtanDown
  have hBridge10 : (q11EdgeS005G027082E0AtanDown ^ 2) = N3.frac (4377585224257682877801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4377585224257682877801 : Int) * (4377585224257682877801 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (19163252395639187692745310890359805098595601 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G027082E0AtanP1 * (q11EdgeS005G027082E0AtanDown ^ 2)) = N3.frac (19163252395639187692745310890359805098595601) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19163252395639187692745310890359805098595601 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (19163252395639187692745310890359805098595601 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G027082E0AtanP1 * (q11EdgeS005G027082E0AtanDown ^ 2)) = q11EdgeS005G027082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082E0AtanDown ^ 2) 1 q11EdgeS005G027082E0AtanP1 q11EdgeS005G027082E0AtanP2 q11EdgeS005G027082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_5ca1959c768a7e4f : q11EdgeS005G027082E0AtanP3 = N3.frac (83888770535870752104459738256441959923508306255143211009199153401) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G027082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082E0AtanP3_exact : (q11EdgeS005G027082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G027082E0AtanP3 := by
  have hBridge1 : q11EdgeS005G027082E0AtanP3 = N3.frac (83888770535870752104459738256441959923508306255143211009199153401) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_5ca1959c768a7e4f
  have hBridge2 : q11EdgeS005G027082E0AtanP2 = N3.frac (19163252395639187692745310890359805098595601) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_67d47d9268b275b5
  have hBridge3 : q11EdgeS005G027082E0AtanDown = N3.frac (-66163322349) (549755813888) := by simp only [q11EdgeS005G027082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-66163322349 : Int) * (-66163322349 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4377585224257682877801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G027082E0AtanDown * q11EdgeS005G027082E0AtanDown) = N3.frac (4377585224257682877801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082E0AtanDown ^ 2) = (q11EdgeS005G027082E0AtanDown * q11EdgeS005G027082E0AtanDown) := pow_two q11EdgeS005G027082E0AtanDown
  have hBridge10 : (q11EdgeS005G027082E0AtanDown ^ 2) = N3.frac (4377585224257682877801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (19163252395639187692745310890359805098595601 : Int) * (4377585224257682877801 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (83888770535870752104459738256441959923508306255143211009199153401 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G027082E0AtanP2 * (q11EdgeS005G027082E0AtanDown ^ 2)) = N3.frac (83888770535870752104459738256441959923508306255143211009199153401) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (83888770535870752104459738256441959923508306255143211009199153401 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (83888770535870752104459738256441959923508306255143211009199153401 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G027082E0AtanP2 * (q11EdgeS005G027082E0AtanDown ^ 2)) = q11EdgeS005G027082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082E0AtanDown ^ 2) 2 q11EdgeS005G027082E0AtanP2 q11EdgeS005G027082E0AtanP3 q11EdgeS005G027082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_3fb844b9b091821e : q11EdgeS005G027082E0AtanP4 = N3.frac (367230242378971066193120766995971308895009310063800024705736893971765170156702536551201) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G027082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082E0AtanP4_exact : (q11EdgeS005G027082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G027082E0AtanP4 := by
  have hBridge1 : q11EdgeS005G027082E0AtanP4 = N3.frac (367230242378971066193120766995971308895009310063800024705736893971765170156702536551201) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_3fb844b9b091821e
  have hBridge2 : q11EdgeS005G027082E0AtanP3 = N3.frac (83888770535870752104459738256441959923508306255143211009199153401) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_5ca1959c768a7e4f
  have hBridge3 : q11EdgeS005G027082E0AtanDown = N3.frac (-66163322349) (549755813888) := by simp only [q11EdgeS005G027082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-66163322349 : Int) * (-66163322349 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4377585224257682877801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G027082E0AtanDown * q11EdgeS005G027082E0AtanDown) = N3.frac (4377585224257682877801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082E0AtanDown ^ 2) = (q11EdgeS005G027082E0AtanDown * q11EdgeS005G027082E0AtanDown) := pow_two q11EdgeS005G027082E0AtanDown
  have hBridge10 : (q11EdgeS005G027082E0AtanDown ^ 2) = N3.frac (4377585224257682877801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (83888770535870752104459738256441959923508306255143211009199153401 : Int) * (4377585224257682877801 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (367230242378971066193120766995971308895009310063800024705736893971765170156702536551201 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G027082E0AtanP3 * (q11EdgeS005G027082E0AtanDown ^ 2)) = N3.frac (367230242378971066193120766995971308895009310063800024705736893971765170156702536551201) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (367230242378971066193120766995971308895009310063800024705736893971765170156702536551201 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (367230242378971066193120766995971308895009310063800024705736893971765170156702536551201 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G027082E0AtanP3 * (q11EdgeS005G027082E0AtanDown ^ 2)) = q11EdgeS005G027082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082E0AtanDown ^ 2) 3 q11EdgeS005G027082E0AtanP3 q11EdgeS005G027082E0AtanP4 q11EdgeS005G027082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_0acc9803095fd15d : q11EdgeS005G027082E0AtanP5 = N3.frac (1607581682938751293362303412831067490215390791727020193826596276362403063108810446455614968801253863262789001) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G027082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082E0AtanP5_exact : (q11EdgeS005G027082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G027082E0AtanP5 := by
  have hBridge1 : q11EdgeS005G027082E0AtanP5 = N3.frac (1607581682938751293362303412831067490215390791727020193826596276362403063108810446455614968801253863262789001) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_0acc9803095fd15d
  have hBridge2 : q11EdgeS005G027082E0AtanP4 = N3.frac (367230242378971066193120766995971308895009310063800024705736893971765170156702536551201) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_3fb844b9b091821e
  have hBridge3 : q11EdgeS005G027082E0AtanDown = N3.frac (-66163322349) (549755813888) := by simp only [q11EdgeS005G027082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-66163322349 : Int) * (-66163322349 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4377585224257682877801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G027082E0AtanDown * q11EdgeS005G027082E0AtanDown) = N3.frac (4377585224257682877801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082E0AtanDown ^ 2) = (q11EdgeS005G027082E0AtanDown * q11EdgeS005G027082E0AtanDown) := pow_two q11EdgeS005G027082E0AtanDown
  have hBridge10 : (q11EdgeS005G027082E0AtanDown ^ 2) = N3.frac (4377585224257682877801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (367230242378971066193120766995971308895009310063800024705736893971765170156702536551201 : Int) * (4377585224257682877801 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (1607581682938751293362303412831067490215390791727020193826596276362403063108810446455614968801253863262789001 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G027082E0AtanP4 * (q11EdgeS005G027082E0AtanDown ^ 2)) = N3.frac (1607581682938751293362303412831067490215390791727020193826596276362403063108810446455614968801253863262789001) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1607581682938751293362303412831067490215390791727020193826596276362403063108810446455614968801253863262789001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (1607581682938751293362303412831067490215390791727020193826596276362403063108810446455614968801253863262789001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G027082E0AtanP4 * (q11EdgeS005G027082E0AtanDown ^ 2)) = q11EdgeS005G027082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082E0AtanDown ^ 2) 4 q11EdgeS005G027082E0AtanP4 q11EdgeS005G027082E0AtanP5 q11EdgeS005G027082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_caa7acb1e28f84e2 : q11EdgeS005G027082E0AtanP6 = N3.frac (7037325822019976833193540874709062186062092526787421350598978263973154261063122847922718952698084390068021486510045645295129866801) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G027082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082E0AtanP6_exact : (q11EdgeS005G027082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G027082E0AtanP6 := by
  have hBridge1 : q11EdgeS005G027082E0AtanP6 = N3.frac (7037325822019976833193540874709062186062092526787421350598978263973154261063122847922718952698084390068021486510045645295129866801) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_caa7acb1e28f84e2
  have hBridge2 : q11EdgeS005G027082E0AtanP5 = N3.frac (1607581682938751293362303412831067490215390791727020193826596276362403063108810446455614968801253863262789001) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_0acc9803095fd15d
  have hBridge3 : q11EdgeS005G027082E0AtanDown = N3.frac (-66163322349) (549755813888) := by simp only [q11EdgeS005G027082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-66163322349 : Int) * (-66163322349 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4377585224257682877801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G027082E0AtanDown * q11EdgeS005G027082E0AtanDown) = N3.frac (4377585224257682877801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082E0AtanDown ^ 2) = (q11EdgeS005G027082E0AtanDown * q11EdgeS005G027082E0AtanDown) := pow_two q11EdgeS005G027082E0AtanDown
  have hBridge10 : (q11EdgeS005G027082E0AtanDown ^ 2) = N3.frac (4377585224257682877801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1607581682938751293362303412831067490215390791727020193826596276362403063108810446455614968801253863262789001 : Int) * (4377585224257682877801 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (7037325822019976833193540874709062186062092526787421350598978263973154261063122847922718952698084390068021486510045645295129866801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G027082E0AtanP5 * (q11EdgeS005G027082E0AtanDown ^ 2)) = N3.frac (7037325822019976833193540874709062186062092526787421350598978263973154261063122847922718952698084390068021486510045645295129866801) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7037325822019976833193540874709062186062092526787421350598978263973154261063122847922718952698084390068021486510045645295129866801 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (7037325822019976833193540874709062186062092526787421350598978263973154261063122847922718952698084390068021486510045645295129866801 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G027082E0AtanP5 * (q11EdgeS005G027082E0AtanDown ^ 2)) = q11EdgeS005G027082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082E0AtanDown ^ 2) 5 q11EdgeS005G027082E0AtanP5 q11EdgeS005G027082E0AtanP6 q11EdgeS005G027082E0AtanP5_exact hBridge19
def q11EdgeS005G027082E0AtanSeries : QI := ⟨((-251174529599314188307207517284639477417982342338764707495033862333929541912019299710700509708501880809843126105809763070834546193411908908485506162291482589 : Rat) / (5005 * 2 ^ 507)), ((-251174529597048396937919942252010982130670937812306068987925078056241300774417303391693184702279299057078975474748199979960937078626940525131028805607645219 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS005G027082E0AtanShifted : QI := ⟨((25039829307282471905418192458822303343467364988358386974302429344327382124523829331734986561210150609684919430666210705793118632262289022632708843851865009427856733743283 : Rat) / (477313995361328125 * 2 ^ 507)), ((25039829307498554609340626784108564324313951618341326193668591014863642652236760762849330139251223757119629640985433877918734439359145001706916840520771164671860866570061 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS005G027082E0AtanPositive : QI := ⟨((25039829307282471905418192458822303343467364988358386974302429344327382124523829331734986561210150609684919430666210705793118632262289022632708843851865009427856733743283 : Rat) / (477313995361328125 * 2 ^ 507)), ((25039829307498554609340626784108564324313951618341326193668591014863642652236760762849330139251223757119629640985433877918734439359145001706916840520771164671860866570061 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS005G027082E0AtanValue : QI := ⟨((137663631045 : Rat) / 1099511627776), ((137663631047 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_396a5edf64256152 : q11EdgeS005G027082E0AtanSeries.lo = N3.frac (-251174529599314188307207517284639477417982342338764707495033862333929541912019299710700509708501880809843126105809763070834546193411908908485506162291482589) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G027082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b25d6b77cef1b362 : q11EdgeS005G027082E0AtanSeries.hi = N3.frac (-251174529597048396937919942252010982130670937812306068987925078056241300774417303391693184702279299057078975474748199979960937078626940525131028805607645219) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G027082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082E0AtanSeries_exact : atser q11EdgeS005G027082E0AtanRatio = q11EdgeS005G027082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G027082E0AtanRatio q11EdgeS005G027082E0AtanDown q11EdgeS005G027082E0AtanUp q11EdgeS005G027082E0AtanH0 q11EdgeS005G027082E0AtanP6 q11EdgeS005G027082E0AtanSeries
    q11EdgeS005G027082E0AtanDown_exact q11EdgeS005G027082E0AtanUp_exact q11EdgeS005G027082E0AtanH0_exact q11EdgeS005G027082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G027082E0AtanDown = N3.frac (-66163322349) (549755813888) := by simp only [q11EdgeS005G027082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G027082E0AtanUp = N3.frac (-132326644697) (1099511627776) := by simp only [q11EdgeS005G027082E0AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G027082E0AtanH0 = N3.frac (966218344243531893418397590182331643391562326461163575715070058094375330606998656620146789200770562842452591194609022533) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_1dda8b77eab9c393
  have hBridge7 : q11EdgeS005G027082E0AtanP6 = N3.frac (7037325822019976833193540874709062186062092526787421350598978263973154261063122847922718952698084390068021486510045645295129866801) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_caa7acb1e28f84e2
  have hInt8 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-66163322349 : Int) * 1 < (0 : Int) * 549755813888 := by decide +kernel
  have hBridge11 : q11EdgeS005G027082E0AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-66163322349 : Int) * (966218344243531893418397590182331643391562326461163575715070058094375330606998656620146789200770562842452591194609022533 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (-63928215769701849222503751286278406206138853832374338089653648430816311662744297953368734861587934828535352492959235748874683490017 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G027082E0AtanDown * q11EdgeS005G027082E0AtanH0) = N3.frac (-63928215769701849222503751286278406206138853832374338089653648430816311662744297953368734861587934828535352492959235748874683490017) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G027082E0AtanDown) = N3.frac (66163322349) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-66163322349) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (66163322349 : Int) * (7037325822019976833193540874709062186062092526787421350598978263973154261063122847922718952698084390068021486510045645295129866801 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (465612856837249129532096447998083103007912842779300076218165143109300218857022296423697759107895040774875559648622305056365392616971996435549 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G027082E0AtanDown) * q11EdgeS005G027082E0AtanP6) = N3.frac (465612856837249129532096447998083103007912842779300076218165143109300218857022296423697759107895040774875559648622305056365392616971996435549) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (465612856837249129532096447998083103007912842779300076218165143109300218857022296423697759107895040774875559648622305056365392616971996435549 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (465612856837249129532096447998083103007912842779300076218165143109300218857022296423697759107895040774875559648622305056365392616971996435549 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G027082E0AtanDown) * q11EdgeS005G027082E0AtanP6) / (13 : Rat)) = N3.frac (465612856837249129532096447998083103007912842779300076218165143109300218857022296423697759107895040774875559648622305056365392616971996435549) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-63928215769701849222503751286278406206138853832374338089653648430816311662744297953368734861587934828535352492959235748874683490017 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (465612856837249129532096447998083103007912842779300076218165143109300218857022296423697759107895040774875559648622305056365392616971996435549 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (-251174529599314188307207517284639477417982342338764707495033862333929541912019299710700509708501880809843126105809763070834546193411908908485506162291482589 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G027082E0AtanDown * q11EdgeS005G027082E0AtanH0) - (((-q11EdgeS005G027082E0AtanDown) * q11EdgeS005G027082E0AtanP6) / (13 : Rat))) = N3.frac (-251174529599314188307207517284639477417982342338764707495033862333929541912019299710700509708501880809843126105809763070834546193411908908485506162291482589) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-63928215769701849222503751286278406206138853832374338089653648430816311662744297953368734861587934828535352492959235748874683490017 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (465612856837249129532096447998083103007912842779300076218165143109300218857022296423697759107895040774875559648622305056365392616971996435549 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (-251174529598955666407442835454899763153023818349448614606093801275241554751825138542180602540255633535330046924413108889905107018518507556170437725036109859 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G027082E0AtanDown * q11EdgeS005G027082E0AtanH0) + (((-q11EdgeS005G027082E0AtanDown) * q11EdgeS005G027082E0AtanP6) / (13 : Rat))) = N3.frac (-251174529598955666407442835454899763153023818349448614606093801275241554751825138542180602540255633535330046924413108889905107018518507556170437725036109859) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-132326644697 : Int) * 549755813888 - (-66163322349 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge44 : (q11EdgeS005G027082E0AtanUp - q11EdgeS005G027082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-251174529598955666407442835454899763153023818349448614606093801275241554751825138542180602540255633535330046924413108889905107018518507556170437725036109859 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (-251174529597048396937919942252010982130670937812306068987925078056241300774417303391693184702279299057078975474748199979960937078626940525131028805607645219 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G027082E0AtanDown * q11EdgeS005G027082E0AtanH0) + (((-q11EdgeS005G027082E0AtanDown) * q11EdgeS005G027082E0AtanP6) / (13 : Rat))) + (q11EdgeS005G027082E0AtanUp - q11EdgeS005G027082E0AtanDown)) = N3.frac (-251174529597048396937919942252010982130670937812306068987925078056241300774417303391693184702279299057078975474748199979960937078626940525131028805607645219) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G027082E0AtanSeries.lo = N3.frac (-251174529599314188307207517284639477417982342338764707495033862333929541912019299710700509708501880809843126105809763070834546193411908908485506162291482589) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_396a5edf64256152
  have hBridge53 : q11EdgeS005G027082E0AtanSeries.hi = N3.frac (-251174529597048396937919942252010982130670937812306068987925078056241300774417303391693184702279299057078975474748199979960937078626940525131028805607645219) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b25d6b77cef1b362
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-251174529599314188307207517284639477417982342338764707495033862333929541912019299710700509708501880809843126105809763070834546193411908908485506162291482589 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (-251174529599314188307207517284639477417982342338764707495033862333929541912019299710700509708501880809843126105809763070834546193411908908485506162291482589 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G027082E0AtanDown * q11EdgeS005G027082E0AtanH0) - (((-q11EdgeS005G027082E0AtanDown) * q11EdgeS005G027082E0AtanP6) / (13 : Rat))) = q11EdgeS005G027082E0AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-251174529597048396937919942252010982130670937812306068987925078056241300774417303391693184702279299057078975474748199979960937078626940525131028805607645219 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (-251174529597048396937919942252010982130670937812306068987925078056241300774417303391693184702279299057078975474748199979960937078626940525131028805607645219 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G027082E0AtanDown * q11EdgeS005G027082E0AtanH0) + (((-q11EdgeS005G027082E0AtanDown) * q11EdgeS005G027082E0AtanP6) / (13 : Rat))) + (q11EdgeS005G027082E0AtanUp - q11EdgeS005G027082E0AtanDown)) = q11EdgeS005G027082E0AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_d1d4ade433ff20c7 : q11EdgeS005G027082E0AtanShifted.lo = N3.frac (25039829307282471905418192458822303343467364988358386974302429344327382124523829331734986561210150609684919430666210705793118632262289022632708843851865009427856733743283) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G027082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f11828da0b66d429 : q11EdgeS005G027082E0AtanShifted.hi = N3.frac (25039829307498554609340626784108564324313951618341326193668591014863642652236760762849330139251223757119629640985433877918734439359145001706916840520771164671860866570061) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G027082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082E0AtanShifted_exact : atanS q11EdgeS005G027082E0AtanReduced = q11EdgeS005G027082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G027082E0AtanReduced q11EdgeS005G027082E0AtanRatio q11EdgeS005G027082E0AtanIndex q11EdgeS005G027082E0AtanSeries q11EdgeS005G027082E0AtanShifted
    q11EdgeS005G027082E0AtanIndex_exact q11EdgeS005G027082E0AtanRatio_exact q11EdgeS005G027082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G027082E0AtanSeries.lo = N3.frac (-251174529599314188307207517284639477417982342338764707495033862333929541912019299710700509708501880809843126105809763070834546193411908908485506162291482589) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_396a5edf64256152
  have hBridge9 : q11EdgeS005G027082E0AtanSeries.hi = N3.frac (-251174529597048396937919942252010982130670937812306068987925078056241300774417303391693184702279299057078975474748199979960937078626940525131028805607645219) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b25d6b77cef1b362
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (-251174529599314188307207517284639477417982342338764707495033862333929541912019299710700509708501880809843126105809763070834546193411908908485506162291482589 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (25039829307282471905418192458822303343467364988358386974302429344327382124523829331734986561210150609684919430666210705793118632262289022632708843851865009427856733743283 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G027082E0AtanSeries.lo) = N3.frac (25039829307282471905418192458822303343467364988358386974302429344327382124523829331734986561210150609684919430666210705793118632262289022632708843851865009427856733743283) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (-251174529597048396937919942252010982130670937812306068987925078056241300774417303391693184702279299057078975474748199979960937078626940525131028805607645219 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (25039829307498554609340626784108564324313951618341326193668591014863642652236760762849330139251223757119629640985433877918734439359145001706916840520771164671860866570061 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G027082E0AtanSeries.hi) = N3.frac (25039829307498554609340626784108564324313951618341326193668591014863642652236760762849330139251223757119629640985433877918734439359145001706916840520771164671860866570061) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G027082E0AtanShifted.lo = N3.frac (25039829307282471905418192458822303343467364988358386974302429344327382124523829331734986561210150609684919430666210705793118632262289022632708843851865009427856733743283) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d1d4ade433ff20c7
  have hBridge21 : q11EdgeS005G027082E0AtanShifted.hi = N3.frac (25039829307498554609340626784108564324313951618341326193668591014863642652236760762849330139251223757119629640985433877918734439359145001706916840520771164671860866570061) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f11828da0b66d429
  have hInt22 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (25039829307282471905418192458822303343467364988358386974302429344327382124523829331734986561210150609684919430666210705793118632262289022632708843851865009427856733743283 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (25039829307282471905418192458822303343467364988358386974302429344327382124523829331734986561210150609684919430666210705793118632262289022632708843851865009427856733743283 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G027082E0AtanSeries.lo) = q11EdgeS005G027082E0AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (25039829307498554609340626784108564324313951618341326193668591014863642652236760762849330139251223757119629640985433877918734439359145001706916840520771164671860866570061 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (25039829307498554609340626784108564324313951618341326193668591014863642652236760762849330139251223757119629640985433877918734439359145001706916840520771164671860866570061 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G027082E0AtanSeries.hi) = q11EdgeS005G027082E0AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G027082E0AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_6e6aae6be480379c : q11EdgeS005G027082E0AtanPositive.lo = N3.frac (25039829307282471905418192458822303343467364988358386974302429344327382124523829331734986561210150609684919430666210705793118632262289022632708843851865009427856733743283) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G027082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_de5d322170a7c67b : q11EdgeS005G027082E0AtanPositive.hi = N3.frac (25039829307498554609340626784108564324313951618341326193668591014863642652236760762849330139251223757119629640985433877918734439359145001706916840520771164671860866570061) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G027082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082E0AtanPositive_exact : atanP q11EdgeS005G027082E0AtanMagnitude = q11EdgeS005G027082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G027082E0AtanMagnitude q11EdgeS005G027082E0AtanReduced q11EdgeS005G027082E0AtanShifted q11EdgeS005G027082E0AtanPositive
    q11EdgeS005G027082E0AtanReduced_exact q11EdgeS005G027082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G027082E0AtanMagnitude = N3.frac (1137259111712085195361) (9035711206075000000000) := by simp only [q11EdgeS005G027082E0AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (9035711206075000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (1137259111712085195361 : Int) * 1 ≤ (1 : Int) * 9035711206075000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G027082E0AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G027082E0AtanShifted.lo = N3.frac (25039829307282471905418192458822303343467364988358386974302429344327382124523829331734986561210150609684919430666210705793118632262289022632708843851865009427856733743283) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d1d4ade433ff20c7
  have hBridge10 : q11EdgeS005G027082E0AtanShifted.hi = N3.frac (25039829307498554609340626784108564324313951618341326193668591014863642652236760762849330139251223757119629640985433877918734439359145001706916840520771164671860866570061) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f11828da0b66d429
  have hBridge11 : q11EdgeS005G027082E0AtanPositive.lo = N3.frac (25039829307282471905418192458822303343467364988358386974302429344327382124523829331734986561210150609684919430666210705793118632262289022632708843851865009427856733743283) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6e6aae6be480379c
  have hBridge12 : q11EdgeS005G027082E0AtanPositive.hi = N3.frac (25039829307498554609340626784108564324313951618341326193668591014863642652236760762849330139251223757119629640985433877918734439359145001706916840520771164671860866570061) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_de5d322170a7c67b
  have hInt13 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt14 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt15 : (25039829307282471905418192458822303343467364988358386974302429344327382124523829331734986561210150609684919430666210705793118632262289022632708843851865009427856733743283 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (25039829307282471905418192458822303343467364988358386974302429344327382124523829331734986561210150609684919430666210705793118632262289022632708843851865009427856733743283 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G027082E0AtanShifted.lo = q11EdgeS005G027082E0AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt19 : (25039829307498554609340626784108564324313951618341326193668591014863642652236760762849330139251223757119629640985433877918734439359145001706916840520771164671860866570061 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (25039829307498554609340626784108564324313951618341326193668591014863642652236760762849330139251223757119629640985433877918734439359145001706916840520771164671860866570061 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G027082E0AtanShifted.hi = q11EdgeS005G027082E0AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G027082E0AtanValue_exact : atanI q11EdgeS005G027082E0AtanArgument = q11EdgeS005G027082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G027082E0AtanArgument q11EdgeS005G027082E0AtanMagnitude q11EdgeS005G027082E0AtanPositive q11EdgeS005G027082E0AtanValue
    q11EdgeS005G027082E0AtanMagnitude_exact q11EdgeS005G027082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G027082E0AtanArgument = N3.frac (1137259111712085195361) (9035711206075000000000) := by simp only [q11EdgeS005G027082E0AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (9035711206075000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 9035711206075000000000 ≤ (1137259111712085195361 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G027082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G027082E0AtanPositive.lo = N3.frac (25039829307282471905418192458822303343467364988358386974302429344327382124523829331734986561210150609684919430666210705793118632262289022632708843851865009427856733743283) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6e6aae6be480379c
  have hBridge10 : q11EdgeS005G027082E0AtanPositive.hi = N3.frac (25039829307498554609340626784108564324313951618341326193668591014863642652236760762849330139251223757119629640985433877918734439359145001706916840520771164671860866570061) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_de5d322170a7c67b
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (137663631045 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) ≤ (25039829307282471905418192458822303343467364988358386974302429344327382124523829331734986561210150609684919430666210705793118632262289022632708843851865009427856733743283 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 140279602850130760935482216797284707720838829360885972536740464522957683856009186887007934549215853382486816599807419905250940984110834224399200158560343756999717036228608 rfl
  have hInt13 : (25039829307282471905418192458822303343467364988358386974302429344327382124523829331734986561210150609684919430666210705793118632262289022632708843851865009427856733743283 : Int) * 1099511627776 < ((137663631045 : Int)+1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 59712096277312965375748428132184698490639362050802739271900566938482131219740277800379355637443696257896335915554373983923038129807090485462973676703656243000282963771391 rfl
  have hBridge14 : (rdn q11EdgeS005G027082E0AtanPositive.lo) = N3.frac (137663631045) 1099511627776 := root129_rdn_cert (137663631045 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((137663631047 : Int)-1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) < (25039829307498554609340626784108564324313951618341326193668591014863642652236760762849330139251223757119629640985433877918734439359145001706916840520771164671860866570061 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 177873349246682259664204660087200125575300346143356422072602664719179865049464843273293070084378165773040046652099692023537092313913537429962018801017086305441712057614335 rfl
  have hInt17 : (25039829307498554609340626784108564324313951618341326193668591014863642652236760762849330139251223757119629640985433877918734439359145001706916840520771164671860866570061 : Int) * 1099511627776 ≤ (137663631047 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 22118349880761466647025984842269280636177845268332289736038366742259950026284621414094220102281383867343105863262101865636886800004387279900155034246913694558287942385664 rfl
  have hBridge18 : (rup q11EdgeS005G027082E0AtanPositive.hi) = N3.frac (137663631047) 1099511627776 := root129_rup_cert (137663631047 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G027082E0AtanValue.lo = N3.frac (137663631045) (1099511627776) := by simp only [q11EdgeS005G027082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G027082E0AtanValue.hi = N3.frac (137663631047) (1099511627776) := by simp only [q11EdgeS005G027082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (137663631045 : Int) * 1099511627776 = (137663631045 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G027082E0AtanPositive.lo) = q11EdgeS005G027082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (137663631047 : Int) * 1099511627776 = (137663631047 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G027082E0AtanPositive.hi) = q11EdgeS005G027082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G027082E0 : EV := ⟨⟨((-37768200327 : Rat) / 1099511627776), ((-9442050081 : Rat) / 274877906944)⟩, ⟨((-898779088599 : Rat) / 2199023255552), ((-898779088597 : Rat) / 2199023255552)⟩, ⟨((137663631045 : Rat) / 1099511627776), ((137663631047 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G027082E0AtU_exact : edge q11EdgeS005G027082E0U q11EdgeS005G027082Y = q11EdgeS005G027082E0 := by
  refine q11Edge082_exact q11EdgeS005G027082E0U q11EdgeS005G027082Y q11EdgeS005G027082E0LogArgument q11EdgeS005G027082E0AtanArgument q11EdgeS005G027082E0LogValue q11EdgeS005G027082E0AtanValue q11EdgeS005G027082E0
    q11EdgeS005G027082E0LogArgument_exact q11EdgeS005G027082E0AtanArgument_exact q11EdgeS005G027082E0LogValue_exact q11EdgeS005G027082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G027082E0U = N3.frac (1137259111712085195361) (13704999256244439445000) := by simp only [q11EdgeS005G027082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 13704999256244439445000 ≤ (1137259111712085195361 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G027082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (2740999851248887889 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 2740999851248887889 ≤ (1807142241215000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G027082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G027082E0LogValue.lo = N3.frac (-898779088599) (1099511627776) := by simp only [q11EdgeS005G027082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G027082E0LogValue.hi = N3.frac (-898779088597) (1099511627776) := by simp only [q11EdgeS005G027082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-898779088599 : Int) * (2199023255552 : Int) = (-898779088599 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082E0LogValue.lo) = N3.frac (-898779088599) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-898779088597 : Int) * (2199023255552 : Int) = (-898779088597 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082E0LogValue.hi) = N3.frac (-898779088597) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G027082E0AtanValue.lo = N3.frac (137663631045) (1099511627776) := by simp only [q11EdgeS005G027082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G027082E0AtanValue.hi = N3.frac (137663631047) (1099511627776) := by simp only [q11EdgeS005G027082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-898779088599 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-3097802344151 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082E0LogValue.lo) - (1 : Rat)) = N3.frac (-3097802344151) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (13704999256244439445000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (30137612081804385893441224048640000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (1137259111712085195361 : Int) * (-3097802344151 : Int) * (30137612081804385893441224048640000 : Int) = (-3523003942168781497185528590683511 : Int) * 13704999256244439445000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G027082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082E0LogValue.lo) - (1 : Rat))) = N3.frac (-3523003942168781497185528590683511) (30137612081804385893441224048640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (47090018877819352958501912576 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (1807142241215000000 : Int) * (137663631045 : Int) * (47090018877819352958501912576 : Int) = (3887152542819627383119921875 : Int) * 2740999851248887889 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G027082Y * q11EdgeS005G027082E0AtanValue.lo) = N3.frac (3887152542819627383119921875) (47090018877819352958501912576) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (30137612081804385893441224048640000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (47090018877819352958501912576 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (30137612081804385893441224048640000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-3523003942168781497185528590683511 : Int) * 47090018877819352958501912576 + (3887152542819627383119921875 : Int) * 30137612081804385893441224048640000) * (30137612081804385893441224048640000 : Int) = (-1035226314764219971988778590683511 : Int) * 30137612081804385893441224048640000 * 47090018877819352958501912576 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G027082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS005G027082Y * q11EdgeS005G027082E0AtanValue.lo)) = N3.frac (-1035226314764219971988778590683511) (30137612081804385893441224048640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-898779088597 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-3097802344149 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082E0LogValue.hi) - (1 : Rat)) = N3.frac (-3097802344149) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (13704999256244439445000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (30137612081804385893441224048640000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (1137259111712085195361 : Int) * (-3097802344149 : Int) * (30137612081804385893441224048640000 : Int) = (-3523003942166506978962104420292789 : Int) * 13704999256244439445000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G027082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082E0LogValue.hi) - (1 : Rat))) = N3.frac (-3523003942166506978962104420292789) (30137612081804385893441224048640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (47090018877819352958501912576 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (1807142241215000000 : Int) * (137663631047 : Int) * (47090018877819352958501912576 : Int) = (3887152542876100578157890625 : Int) * 2740999851248887889 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G027082Y * q11EdgeS005G027082E0AtanValue.hi) = N3.frac (3887152542876100578157890625) (47090018877819352958501912576) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (30137612081804385893441224048640000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (47090018877819352958501912576 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (30137612081804385893441224048640000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-3523003942166506978962104420292789 : Int) * 47090018877819352958501912576 + (3887152542876100578157890625 : Int) * 30137612081804385893441224048640000) * (30137612081804385893441224048640000 : Int) = (-1035226314725802608941054420292789 : Int) * 30137612081804385893441224048640000 * 47090018877819352958501912576 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G027082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS005G027082Y * q11EdgeS005G027082E0AtanValue.hi)) = N3.frac (-1035226314725802608941054420292789) (30137612081804385893441224048640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (30137612081804385893441224048640000 : Nat) := by decide +kernel
  have hInt79 : (-37768200327 : Int) * 30137612081804385893441224048640000 ≤ (-1035226314764219971988778590683511 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-1035226314764219971988778590683511 : Int) * 1099511627776 < ((-37768200327 : Int)+1) * 30137612081804385893441224048640000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G027082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS005G027082Y * q11EdgeS005G027082E0AtanValue.lo))) = N3.frac (-37768200327) 1099511627776 := root129_rdn_cert (-37768200327 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (30137612081804385893441224048640000 : Nat) := by decide +kernel
  have hInt83 : ((-37768200324 : Int)-1) * 30137612081804385893441224048640000 < (-1035226314725802608941054420292789 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-1035226314725802608941054420292789 : Int) * 1099511627776 ≤ (-37768200324 : Int) * 30137612081804385893441224048640000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G027082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS005G027082Y * q11EdgeS005G027082E0AtanValue.hi))) = N3.frac (-37768200324) 1099511627776 := root129_rup_cert (-37768200324 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G027082E0.g.lo = N3.frac (-37768200327) (1099511627776) := by simp only [q11EdgeS005G027082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-37768200327 : Int) * 1099511627776 = (-37768200327 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G027082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS005G027082Y * q11EdgeS005G027082E0AtanValue.lo))) = q11EdgeS005G027082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G027082E0.g.hi = N3.frac (-9442050081) (274877906944) := by simp only [q11EdgeS005G027082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-37768200324 : Int) * 274877906944 = (-9442050081 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G027082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS005G027082Y * q11EdgeS005G027082E0AtanValue.hi))) = q11EdgeS005G027082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G027082E0.l.lo = N3.frac (-898779088599) (2199023255552) := by simp only [q11EdgeS005G027082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-898779088599 : Int) * 2199023255552 = (-898779088599 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082E0LogValue.lo) = q11EdgeS005G027082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G027082E0.l.hi = N3.frac (-898779088597) (2199023255552) := by simp only [q11EdgeS005G027082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-898779088597 : Int) * 2199023255552 = (-898779088597 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082E0LogValue.hi) = q11EdgeS005G027082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G027082E0.a.lo = N3.frac (137663631045) (1099511627776) := by simp only [q11EdgeS005G027082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (137663631045 : Int) * 1099511627776 = (137663631045 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G027082E0AtanValue.lo = q11EdgeS005G027082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G027082E0.a.hi = N3.frac (137663631047) (1099511627776) := by simp only [q11EdgeS005G027082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (137663631047 : Int) * 1099511627776 = (137663631047 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G027082E0AtanValue.hi = q11EdgeS005G027082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G027082E0_exact : edge (q11EdgeS005G027082X) q11EdgeS005G027082Y = q11EdgeS005G027082E0 := by
  rw [q11EdgeS005G027082E0U_exact]
  exact q11EdgeS005G027082E0AtU_exact

end Li2Lean.P0.Q11Data
end
