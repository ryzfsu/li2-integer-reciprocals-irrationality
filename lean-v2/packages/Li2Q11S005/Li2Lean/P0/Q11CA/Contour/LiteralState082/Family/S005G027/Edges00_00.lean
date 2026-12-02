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

def q11EdgeS005G027082P00U : Rat := ((-2288990702349024665889 : Rat) / 13704999256244439445000)
def q11EdgeS005G027082P00LogArgument : Rat := ((86883555435029612351004598345554928080160321 : Rat) / 187827004613660638359783856482271908025000000)
def q11EdgeS005G027082P00AtanArgument : Rat := ((-2288990702349024665889 : Rat) / 9035711206075000000000)
theorem q11EdgeS005G027082P00U_exact : q11EdgeS005G027082X - pinnedEdge 0 = q11EdgeS005G027082P00U := by
  have hBridge1 : q11EdgeS005G027082X = N3.frac (1137259111712085195361) (13704999256244439445000) := by simp only [q11EdgeS005G027082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (13704999256244439445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (13704999256244439445000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1137259111712085195361 : Int) * 32 - (8 : Int) * 13704999256244439445000) * (13704999256244439445000 : Int) = (-2288990702349024665889 : Int) * 13704999256244439445000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G027082X - pinnedEdge 0) = N3.frac (-2288990702349024665889) (13704999256244439445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G027082P00U = N3.frac (-2288990702349024665889) (13704999256244439445000) := by simp only [q11EdgeS005G027082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (13704999256244439445000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (13704999256244439445000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-2288990702349024665889 : Int) * 13704999256244439445000 = (-2288990702349024665889 : Int) * 13704999256244439445000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G027082X - pinnedEdge 0) = q11EdgeS005G027082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G027082P00LogArgument_exact : q11EdgeS005G027082P00U ^ 2 + q11EdgeS005G027082Y ^ 2 = q11EdgeS005G027082P00LogArgument := by
  have hBridge1 : q11EdgeS005G027082P00U = N3.frac (-2288990702349024665889) (13704999256244439445000) := by simp only [q11EdgeS005G027082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (13704999256244439445000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (13704999256244439445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (187827004613660638359783856482271908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-2288990702349024665889 : Int) * (-2288990702349024665889 : Int) * (187827004613660638359783856482271908025000000 : Int) = (5239478435440281234098973345554928080160321 : Int) * 13704999256244439445000 * 13704999256244439445000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G027082P00U * q11EdgeS005G027082P00U) = N3.frac (5239478435440281234098973345554928080160321) (187827004613660638359783856482271908025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082P00U ^ 2) = (q11EdgeS005G027082P00U * q11EdgeS005G027082P00U) := pow_two q11EdgeS005G027082P00U
  have hBridge8 : (q11EdgeS005G027082P00U ^ 2) = N3.frac (5239478435440281234098973345554928080160321) (187827004613660638359783856482271908025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((5239478435440281234098973345554928080160321 : Int) * 7513080184546425534391354259290876321 + (3265763079983573244676225000000000000 : Int) * 187827004613660638359783856482271908025000000) * (187827004613660638359783856482271908025000000 : Int) = (86883555435029612351004598345554928080160321 : Int) * 187827004613660638359783856482271908025000000 * 7513080184546425534391354259290876321 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G027082P00U ^ 2) + (q11EdgeS005G027082Y ^ 2)) = N3.frac (86883555435029612351004598345554928080160321) (187827004613660638359783856482271908025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G027082P00LogArgument = N3.frac (86883555435029612351004598345554928080160321) (187827004613660638359783856482271908025000000) := by simp only [q11EdgeS005G027082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (187827004613660638359783856482271908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (187827004613660638359783856482271908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (86883555435029612351004598345554928080160321 : Int) * 187827004613660638359783856482271908025000000 = (86883555435029612351004598345554928080160321 : Int) * 187827004613660638359783856482271908025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G027082P00U ^ 2) + (q11EdgeS005G027082Y ^ 2)) = q11EdgeS005G027082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G027082P00AtanArgument_exact : q11EdgeS005G027082P00U / q11EdgeS005G027082Y = q11EdgeS005G027082P00AtanArgument := by
  have hBridge1 : q11EdgeS005G027082P00U = N3.frac (-2288990702349024665889) (13704999256244439445000) := by simp only [q11EdgeS005G027082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G027082Y = N3.frac (1807142241215000000) (2740999851248887889) := by simp only [q11EdgeS005G027082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (13704999256244439445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (9035711206075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1807142241215000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-2288990702349024665889 : Int) * 2740999851248887889 * (9035711206075000000000 : Int) = (-2288990702349024665889 : Int) * 13704999256244439445000 * (1807142241215000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G027082P00U / q11EdgeS005G027082Y) = N3.frac (-2288990702349024665889) (9035711206075000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G027082P00AtanArgument = N3.frac (-2288990702349024665889) (9035711206075000000000) := by simp only [q11EdgeS005G027082P00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (9035711206075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (9035711206075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-2288990702349024665889 : Int) * 9035711206075000000000 = (-2288990702349024665889 : Int) * 9035711206075000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G027082P00U / q11EdgeS005G027082Y) = q11EdgeS005G027082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G027082P00LogK : Int := -1
def q11EdgeS005G027082P00LogDown : Rat := ((508603540049 : Rat) / 549755813888)
def q11EdgeS005G027082P00LogUp : Rat := ((1017207080099 : Rat) / 1099511627776)
def q11EdgeS005G027082P00LogY : Rat := ((-41152273839 : Rat) / 1058359353937)
theorem q11EdgeS005G027082P00LogK_exact : logRed q11EdgeS005G027082P00LogArgument = q11EdgeS005G027082P00LogK := by
  have hBridge1 : q11EdgeS005G027082P00LogArgument = N3.frac (86883555435029612351004598345554928080160321) (187827004613660638359783856482271908025000000) := by simp only [q11EdgeS005G027082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (187827004613660638359783856482271908025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (68429449054822183170147779757047730219134081 : Int) * 86883555435029612351004598345554928080160321 + (-31653562503284312037841760630328821213232331 : Int) * 187827004613660638359783856482271908025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G027082P00LogArgument.num = (86883555435029612351004598345554928080160321 : Int) ∧ q11EdgeS005G027082P00LogArgument.den = (187827004613660638359783856482271908025000000 : Nat) := N3.canonical hInt2 (68429449054822183170147779757047730219134081) (-31653562503284312037841760630328821213232331) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 86883555435029612351004598345554928080160321 := by decide +kernel
  have hInt6 : (86883555435029612351004598345554928080160321 : Nat) < 2 ^ (145 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 86883555435029612351004598345554928080160321 = 145 := N3.log2 hInt5 hInt6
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
  have hInt22 : (86883555435029612351004598345554928080160321 : Int) * 4 * (46956751153415159589945964120567977006250000 : Int) = (86883555435029612351004598345554928080160321 : Int) * 187827004613660638359783856482271908025000000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G027082P00LogArgument / pow2z (-2 : Int)) = N3.frac (86883555435029612351004598345554928080160321) (46956751153415159589945964120567977006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt42 : (4 : Int) * 46956751153415159589945964120567977006250000 < (86883555435029612351004598345554928080160321 : Int) * 3 := by decide +kernel
  have hBridge43 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS005G027082P00LogArgument / pow2z (-2 : Int)) := by simpa only [hBridge31, hBridge23] using N3.lt hInt40 hInt41 hInt42
  have hInt44 : (145 : Int) - 147 = -2 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G027082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G027082P00LogArgument.den : Int) = -2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 86883555435029612351004598345554928080160321 : Int) - (Nat.log2 187827004613660638359783856482271908025000000 : Int)) = -2
    rw [hBridge7, hBridge10]
    exact hInt44
  exact root129_logRed_upper q11EdgeS005G027082P00LogArgument (-2) he hBridge43
theorem q11EdgeS005G027082P00LogDown_exact : rdn (q11EdgeS005G027082P00LogArgument / pow2z q11EdgeS005G027082P00LogK) = q11EdgeS005G027082P00LogDown := by
  have hInt1 : (-1 : Int) < 0 := by decide +kernel
  have hInt2 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge3 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge3]
  have hBridge6 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge5
  have hBridge7 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS005G027082P00LogK = pow2z (-1 : Int) := by simp only [q11EdgeS005G027082P00LogK]
  have hBridge9 : pow2z q11EdgeS005G027082P00LogK = N3.frac (1) (2) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS005G027082P00LogArgument = N3.frac (86883555435029612351004598345554928080160321) (187827004613660638359783856482271908025000000) := by simp only [q11EdgeS005G027082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (187827004613660638359783856482271908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (93913502306830319179891928241135954012500000 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (86883555435029612351004598345554928080160321 : Int) * 2 * (93913502306830319179891928241135954012500000 : Int) = (86883555435029612351004598345554928080160321 : Int) * 187827004613660638359783856482271908025000000 * (1 : Int) := by decide +kernel
  have hBridge16 : (q11EdgeS005G027082P00LogArgument / pow2z q11EdgeS005G027082P00LogK) = N3.frac (86883555435029612351004598345554928080160321) (93913502306830319179891928241135954012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (93913502306830319179891928241135954012500000 : Nat) := by decide +kernel
  have hInt18 : (1017207080098 : Int) * 93913502306830319179891928241135954012500000 ≤ (86883555435029612351004598345554928080160321 : Int) * 1099511627776 := by decide +kernel
  have hInt19 : (86883555435029612351004598345554928080160321 : Int) * 1099511627776 < ((1017207080098 : Int)+1) * 93913502306830319179891928241135954012500000 := by decide +kernel
  have hBridge20 : (rdn (q11EdgeS005G027082P00LogArgument / pow2z q11EdgeS005G027082P00LogK)) = N3.frac (1017207080098) 1099511627776 := root129_rdn_cert (1017207080098 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G027082P00LogDown = N3.frac (508603540049) (549755813888) := by simp only [q11EdgeS005G027082P00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1017207080098 : Int) * 549755813888 = (508603540049 : Int) * 1099511627776 := by decide +kernel
  have hBridge25 : (rdn (q11EdgeS005G027082P00LogArgument / pow2z q11EdgeS005G027082P00LogK)) = q11EdgeS005G027082P00LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS005G027082P00LogUp_exact : rup (q11EdgeS005G027082P00LogArgument / pow2z q11EdgeS005G027082P00LogK) = q11EdgeS005G027082P00LogUp := by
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
  have hBridge15 : pow2z q11EdgeS005G027082P00LogK = pow2z (-1 : Int) := by simp only [q11EdgeS005G027082P00LogK]
  have hBridge16 : pow2z q11EdgeS005G027082P00LogK = N3.frac (1) (2) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS005G027082P00LogArgument = N3.frac (86883555435029612351004598345554928080160321) (187827004613660638359783856482271908025000000) := by simp only [q11EdgeS005G027082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt18 : (187827004613660638359783856482271908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (93913502306830319179891928241135954012500000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (86883555435029612351004598345554928080160321 : Int) * 2 * (93913502306830319179891928241135954012500000 : Int) = (86883555435029612351004598345554928080160321 : Int) * 187827004613660638359783856482271908025000000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G027082P00LogArgument / pow2z q11EdgeS005G027082P00LogK) = N3.frac (86883555435029612351004598345554928080160321) (93913502306830319179891928241135954012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (93913502306830319179891928241135954012500000 : Nat) := by decide +kernel
  have hInt25 : ((1017207080099 : Int)-1) * 93913502306830319179891928241135954012500000 < (86883555435029612351004598345554928080160321 : Int) * 1099511627776 := by decide +kernel
  have hInt26 : (86883555435029612351004598345554928080160321 : Int) * 1099511627776 ≤ (1017207080099 : Int) * 93913502306830319179891928241135954012500000 := by decide +kernel
  have hBridge27 : (rup (q11EdgeS005G027082P00LogArgument / pow2z q11EdgeS005G027082P00LogK)) = N3.frac (1017207080099) 1099511627776 := root129_rup_cert (1017207080099 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS005G027082P00LogUp = N3.frac (1017207080099) (1099511627776) := by simp only [q11EdgeS005G027082P00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt29 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1017207080099 : Int) * 1099511627776 = (1017207080099 : Int) * 1099511627776 := by decide +kernel
  have hBridge32 : (rup (q11EdgeS005G027082P00LogArgument / pow2z q11EdgeS005G027082P00LogK)) = q11EdgeS005G027082P00LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS005G027082P00LogY_exact : logCoordinate q11EdgeS005G027082P00LogDown = q11EdgeS005G027082P00LogY := by
  have hBridge1 : q11EdgeS005G027082P00LogDown = N3.frac (508603540049) (549755813888) := by simp only [q11EdgeS005G027082P00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((508603540049 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-41152273839 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G027082P00LogDown - (1 : Rat)) = N3.frac (-41152273839) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((508603540049 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1058359353937 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G027082P00LogDown + (1 : Rat)) = N3.frac (1058359353937) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1058359353937 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1058359353937 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-41152273839 : Int) * 549755813888 * (1058359353937 : Int) = (-41152273839 : Int) * 549755813888 * (1058359353937 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G027082P00LogDown - (1 : Rat)) / (q11EdgeS005G027082P00LogDown + (1 : Rat))) = N3.frac (-41152273839) (1058359353937) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G027082P00LogDown = ((q11EdgeS005G027082P00LogDown - (1 : Rat)) / (q11EdgeS005G027082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G027082P00LogDown = N3.frac (-41152273839) (1058359353937) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G027082P00LogY = N3.frac (-41152273839) (1058359353937) := by simp only [q11EdgeS005G027082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1058359353937 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1058359353937 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-41152273839 : Int) * 1058359353937 = (-41152273839 : Int) * 1058359353937 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G027082P00LogDown = q11EdgeS005G027082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G027082P00LogH0 : Rat := ((679221253982558216818175348884977308032578485699606745591187632465472591242141717380210129708711591759235436460438711403148 : Rat) / 678878812333384700947412741811967227433229182323728361860475559264273636115767314411196570010398542507737916209083372776865)
def q11EdgeS005G027082P00LogH1 : Rat := ((606624799746918752655755480100200637131756764759979520692712942904361042113237982539701763188526369 : Rat) / 1818223239362536803336069015403853234292301379796397422598631853820344103233767429650594793758666755)
def q11EdgeS005G027082P00LogH2 : Rat := ((108332544514704253744957869418884965484156133383241207189178405307942582368 : Rat) / 541077711612820804097294380203549983849094552998460913160846312232305530465)
def q11EdgeS005G027082P00LogH3 : Rat := ((13817717860008413090146689065405558859540164017655 : Rat) / 96610278759876385407528964874014827287685452473997)
def q11EdgeS005G027082P00LogH4 : Rat := ((12336611329504464805580948 : Rat) / 110892327684528459702596931)
def q11EdgeS005G027082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G027082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G027082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G027082P00LogP1 : Rat := ((1693509642120043797921 : Rat) / 1120124522065944037399969)
def q11EdgeS005G027082P00LogP2 : Rat := ((2867974907953558822497436621983297883922241 : Rat) / 1254678944933459550747129413948244510229681200961)
def q11EdgeS005G027082P00LogP3 : Rat := ((4856943159977696954406451030553293119770379789162430413481460961 : Rat) / 1405396653539794296356608779749480477530115722073924449768431979824170209)
def q11EdgeS005G027082P00LogP4 : Rat := ((8225280072651224200451505035304583651193920715039298130716538308101278935682134462081 : Rat) / 1574219254859339223667592221128877259127533662161383049868945327982981907561703402294887267323521)
def q11EdgeS005G027082P00LogP5 : Rat := ((13929591112172702545453336287332128087510886953211549161980907324009291757699557724431336990658001601133601 : Rat) / 1763321590476323898564708420290823967359036837204489251585650803283827626274720297171939142884152058461656925218398370849)
def q11EdgeS005G027082P00LogP6 : Rat := ((23589896859254136350514985811284283991190461211583806488870488962682346624118929036747664763933299658317592832709018442967043521 : Rat) / 1975139753780852604107514029359794469771082248273382028064117268599722276919655330180727863531031478599343655785301302781573613148683755403103681)
theorem q11EdgeS005G027082P00LogH6_exact : hsum (q11EdgeS005G027082P00LogY ^ 2) 6 0 = q11EdgeS005G027082P00LogH6 := by
  have hBridge1 : q11EdgeS005G027082P00LogY = N3.frac (-41152273839) (1058359353937) := by simp only [q11EdgeS005G027082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1058359353937 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1058359353937 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1120124522065944037399969 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-41152273839 : Int) * (-41152273839 : Int) * (1120124522065944037399969 : Int) = (1693509642120043797921 : Int) * 1058359353937 * 1058359353937 := by decide +kernel
  have hBridge6 : (q11EdgeS005G027082P00LogY * q11EdgeS005G027082P00LogY) = N3.frac (1693509642120043797921) (1120124522065944037399969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082P00LogY ^ 2) = (q11EdgeS005G027082P00LogY * q11EdgeS005G027082P00LogY) := pow_two q11EdgeS005G027082P00LogY
  have hBridge8 : (q11EdgeS005G027082P00LogY ^ 2) = N3.frac (1693509642120043797921) (1120124522065944037399969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082P00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G027082P00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G027082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G027082P00LogH5_exact : hsum (q11EdgeS005G027082P00LogY ^ 2) 5 1 = q11EdgeS005G027082P00LogH5 := by
  have hBridge1 : q11EdgeS005G027082P00LogY = N3.frac (-41152273839) (1058359353937) := by simp only [q11EdgeS005G027082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1058359353937 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1058359353937 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1120124522065944037399969 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-41152273839 : Int) * (-41152273839 : Int) * (1120124522065944037399969 : Int) = (1693509642120043797921 : Int) * 1058359353937 * 1058359353937 := by decide +kernel
  have hBridge6 : (q11EdgeS005G027082P00LogY * q11EdgeS005G027082P00LogY) = N3.frac (1693509642120043797921) (1120124522065944037399969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082P00LogY ^ 2) = (q11EdgeS005G027082P00LogY * q11EdgeS005G027082P00LogY) := pow_two q11EdgeS005G027082P00LogY
  have hBridge8 : (q11EdgeS005G027082P00LogY ^ 2) = N3.frac (1693509642120043797921) (1120124522065944037399969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082P00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G027082P00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G027082P00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G027082P00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1120124522065944037399969 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1693509642120043797921 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1120124522065944037399969 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G027082P00LogY ^ 2) * q11EdgeS005G027082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G027082P00LogY ^ 2) * q11EdgeS005G027082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G027082P00LogY ^ 2) * q11EdgeS005G027082P00LogH6)) = q11EdgeS005G027082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G027082P00LogY ^ 2) 5 0 q11EdgeS005G027082P00LogH6 q11EdgeS005G027082P00LogH5 q11EdgeS005G027082P00LogH6_exact hBridge32
theorem q11EdgeS005G027082P00LogH4_exact : hsum (q11EdgeS005G027082P00LogY ^ 2) 4 2 = q11EdgeS005G027082P00LogH4 := by
  have hBridge1 : q11EdgeS005G027082P00LogY = N3.frac (-41152273839) (1058359353937) := by simp only [q11EdgeS005G027082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1058359353937 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1058359353937 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1120124522065944037399969 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-41152273839 : Int) * (-41152273839 : Int) * (1120124522065944037399969 : Int) = (1693509642120043797921 : Int) * 1058359353937 * 1058359353937 := by decide +kernel
  have hBridge6 : (q11EdgeS005G027082P00LogY * q11EdgeS005G027082P00LogY) = N3.frac (1693509642120043797921) (1120124522065944037399969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082P00LogY ^ 2) = (q11EdgeS005G027082P00LogY * q11EdgeS005G027082P00LogY) := pow_two q11EdgeS005G027082P00LogY
  have hBridge8 : (q11EdgeS005G027082P00LogY ^ 2) = N3.frac (1693509642120043797921) (1120124522065944037399969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082P00LogH4 = N3.frac (12336611329504464805580948) (110892327684528459702596931) := by simp only [q11EdgeS005G027082P00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G027082P00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G027082P00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1120124522065944037399969 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (12321369742725384411399659 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1693509642120043797921 : Int) * (1 : Int) * (12321369742725384411399659 : Int) = (1693509642120043797921 : Int) * 1120124522065944037399969 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G027082P00LogY ^ 2) * q11EdgeS005G027082P00LogH5) = N3.frac (1693509642120043797921) (12321369742725384411399659) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (12321369742725384411399659 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (110892327684528459702596931 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 12321369742725384411399659 + (1693509642120043797921 : Int) * 9) * (110892327684528459702596931 : Int) = (12336611329504464805580948 : Int) * 9 * 12321369742725384411399659 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G027082P00LogY ^ 2) * q11EdgeS005G027082P00LogH5)) = N3.frac (12336611329504464805580948) (110892327684528459702596931) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (110892327684528459702596931 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (110892327684528459702596931 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (12336611329504464805580948 : Int) * 110892327684528459702596931 = (12336611329504464805580948 : Int) * 110892327684528459702596931 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G027082P00LogY ^ 2) * q11EdgeS005G027082P00LogH5)) = q11EdgeS005G027082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G027082P00LogY ^ 2) 4 1 q11EdgeS005G027082P00LogH5 q11EdgeS005G027082P00LogH4 q11EdgeS005G027082P00LogH5_exact hBridge32
theorem q11EdgeS005G027082P00LogH3_exact : hsum (q11EdgeS005G027082P00LogY ^ 2) 3 3 = q11EdgeS005G027082P00LogH3 := by
  have hBridge1 : q11EdgeS005G027082P00LogY = N3.frac (-41152273839) (1058359353937) := by simp only [q11EdgeS005G027082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1058359353937 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1058359353937 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1120124522065944037399969 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-41152273839 : Int) * (-41152273839 : Int) * (1120124522065944037399969 : Int) = (1693509642120043797921 : Int) * 1058359353937 * 1058359353937 := by decide +kernel
  have hBridge6 : (q11EdgeS005G027082P00LogY * q11EdgeS005G027082P00LogY) = N3.frac (1693509642120043797921) (1120124522065944037399969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082P00LogY ^ 2) = (q11EdgeS005G027082P00LogY * q11EdgeS005G027082P00LogY) := pow_two q11EdgeS005G027082P00LogY
  have hBridge8 : (q11EdgeS005G027082P00LogY ^ 2) = N3.frac (1693509642120043797921) (1120124522065944037399969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082P00LogH3 = N3.frac (13817717860008413090146689065405558859540164017655) (96610278759876385407528964874014827287685452473997) := by simp only [q11EdgeS005G027082P00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G027082P00LogH4 = N3.frac (12336611329504464805580948) (110892327684528459702596931) := by simp only [q11EdgeS005G027082P00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1120124522065944037399969 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (110892327684528459702596931 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (13801468394268055058218423553430689612526493210571 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1693509642120043797921 : Int) * (12336611329504464805580948 : Int) * (13801468394268055058218423553430689612526493210571 : Int) = (2321352248622575989752215996409892430524401012 : Int) * 1120124522065944037399969 * 110892327684528459702596931 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G027082P00LogY ^ 2) * q11EdgeS005G027082P00LogH4) = N3.frac (2321352248622575989752215996409892430524401012) (13801468394268055058218423553430689612526493210571) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (13801468394268055058218423553430689612526493210571 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (96610278759876385407528964874014827287685452473997 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 13801468394268055058218423553430689612526493210571 + (2321352248622575989752215996409892430524401012 : Int) * 7) * (96610278759876385407528964874014827287685452473997 : Int) = (13817717860008413090146689065405558859540164017655 : Int) * 7 * 13801468394268055058218423553430689612526493210571 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G027082P00LogY ^ 2) * q11EdgeS005G027082P00LogH4)) = N3.frac (13817717860008413090146689065405558859540164017655) (96610278759876385407528964874014827287685452473997) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (96610278759876385407528964874014827287685452473997 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (96610278759876385407528964874014827287685452473997 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (13817717860008413090146689065405558859540164017655 : Int) * 96610278759876385407528964874014827287685452473997 = (13817717860008413090146689065405558859540164017655 : Int) * 96610278759876385407528964874014827287685452473997 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G027082P00LogY ^ 2) * q11EdgeS005G027082P00LogH4)) = q11EdgeS005G027082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G027082P00LogY ^ 2) 3 2 q11EdgeS005G027082P00LogH4 q11EdgeS005G027082P00LogH3 q11EdgeS005G027082P00LogH4_exact hBridge32
theorem q11EdgeS005G027082P00LogH2_exact : hsum (q11EdgeS005G027082P00LogY ^ 2) 2 4 = q11EdgeS005G027082P00LogH2 := by
  have hBridge1 : q11EdgeS005G027082P00LogY = N3.frac (-41152273839) (1058359353937) := by simp only [q11EdgeS005G027082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1058359353937 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1058359353937 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1120124522065944037399969 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-41152273839 : Int) * (-41152273839 : Int) * (1120124522065944037399969 : Int) = (1693509642120043797921 : Int) * 1058359353937 * 1058359353937 := by decide +kernel
  have hBridge6 : (q11EdgeS005G027082P00LogY * q11EdgeS005G027082P00LogY) = N3.frac (1693509642120043797921) (1120124522065944037399969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082P00LogY ^ 2) = (q11EdgeS005G027082P00LogY * q11EdgeS005G027082P00LogY) := pow_two q11EdgeS005G027082P00LogY
  have hBridge8 : (q11EdgeS005G027082P00LogY ^ 2) = N3.frac (1693509642120043797921) (1120124522065944037399969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082P00LogH2 = N3.frac (108332544514704253744957869418884965484156133383241207189178405307942582368) (541077711612820804097294380203549983849094552998460913160846312232305530465) := by simp only [q11EdgeS005G027082P00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G027082P00LogH3 = N3.frac (13817717860008413090146689065405558859540164017655) (96610278759876385407528964874014827287685452473997) := by simp only [q11EdgeS005G027082P00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1120124522065944037399969 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (96610278759876385407528964874014827287685452473997 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (108215542322564160819458876040709996769818910599692182632169262446461106093 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1693509642120043797921 : Int) * (13817717860008413090146689065405558859540164017655 : Int) * (108215542322564160819458876040709996769818910599692182632169262446461106093 : Int) = (23400438428018585099798675634993742867444556709804911401828572296295255 : Int) * 1120124522065944037399969 * 96610278759876385407528964874014827287685452473997 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G027082P00LogY ^ 2) * q11EdgeS005G027082P00LogH3) = N3.frac (23400438428018585099798675634993742867444556709804911401828572296295255) (108215542322564160819458876040709996769818910599692182632169262446461106093) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (108215542322564160819458876040709996769818910599692182632169262446461106093 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (541077711612820804097294380203549983849094552998460913160846312232305530465 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 108215542322564160819458876040709996769818910599692182632169262446461106093 + (23400438428018585099798675634993742867444556709804911401828572296295255 : Int) * 5) * (541077711612820804097294380203549983849094552998460913160846312232305530465 : Int) = (108332544514704253744957869418884965484156133383241207189178405307942582368 : Int) * 5 * 108215542322564160819458876040709996769818910599692182632169262446461106093 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G027082P00LogY ^ 2) * q11EdgeS005G027082P00LogH3)) = N3.frac (108332544514704253744957869418884965484156133383241207189178405307942582368) (541077711612820804097294380203549983849094552998460913160846312232305530465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (541077711612820804097294380203549983849094552998460913160846312232305530465 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (541077711612820804097294380203549983849094552998460913160846312232305530465 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (108332544514704253744957869418884965484156133383241207189178405307942582368 : Int) * 541077711612820804097294380203549983849094552998460913160846312232305530465 = (108332544514704253744957869418884965484156133383241207189178405307942582368 : Int) * 541077711612820804097294380203549983849094552998460913160846312232305530465 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G027082P00LogY ^ 2) * q11EdgeS005G027082P00LogH3)) = q11EdgeS005G027082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G027082P00LogY ^ 2) 2 3 q11EdgeS005G027082P00LogH3 q11EdgeS005G027082P00LogH2 q11EdgeS005G027082P00LogH3_exact hBridge32
theorem q11EdgeS005G027082P00LogH1_exact : hsum (q11EdgeS005G027082P00LogY ^ 2) 1 5 = q11EdgeS005G027082P00LogH1 := by
  have hBridge1 : q11EdgeS005G027082P00LogY = N3.frac (-41152273839) (1058359353937) := by simp only [q11EdgeS005G027082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1058359353937 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1058359353937 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1120124522065944037399969 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-41152273839 : Int) * (-41152273839 : Int) * (1120124522065944037399969 : Int) = (1693509642120043797921 : Int) * 1058359353937 * 1058359353937 := by decide +kernel
  have hBridge6 : (q11EdgeS005G027082P00LogY * q11EdgeS005G027082P00LogY) = N3.frac (1693509642120043797921) (1120124522065944037399969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082P00LogY ^ 2) = (q11EdgeS005G027082P00LogY * q11EdgeS005G027082P00LogY) := pow_two q11EdgeS005G027082P00LogY
  have hBridge8 : (q11EdgeS005G027082P00LogY ^ 2) = N3.frac (1693509642120043797921) (1120124522065944037399969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082P00LogH1 = N3.frac (606624799746918752655755480100200637131756764759979520692712942904361042113237982539701763188526369) (1818223239362536803336069015403853234292301379796397422598631853820344103233767429650594793758666755) := by simp only [q11EdgeS005G027082P00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G027082P00LogH2 = N3.frac (108332544514704253744957869418884965484156133383241207189178405307942582368) (541077711612820804097294380203549983849094552998460913160846312232305530465) := by simp only [q11EdgeS005G027082P00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1120124522065944037399969 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (541077711612820804097294380203549983849094552998460913160846312232305530465 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (606074413120845601112023005134617744764100459932132474199543951273448034411255809883531597919555585 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1693509642120043797921 : Int) * (108332544514704253744957869418884965484156133383241207189178405307942582368 : Int) * (606074413120845601112023005134617744764100459932132474199543951273448034411255809883531597919555585 : Int) = (183462208691050514577491655194297455885434942615682164389663876971002567327390885390055089656928 : Int) * 1120124522065944037399969 * 541077711612820804097294380203549983849094552998460913160846312232305530465 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G027082P00LogY ^ 2) * q11EdgeS005G027082P00LogH2) = N3.frac (183462208691050514577491655194297455885434942615682164389663876971002567327390885390055089656928) (606074413120845601112023005134617744764100459932132474199543951273448034411255809883531597919555585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (606074413120845601112023005134617744764100459932132474199543951273448034411255809883531597919555585 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1818223239362536803336069015403853234292301379796397422598631853820344103233767429650594793758666755 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 606074413120845601112023005134617744764100459932132474199543951273448034411255809883531597919555585 + (183462208691050514577491655194297455885434942615682164389663876971002567327390885390055089656928 : Int) * 3) * (1818223239362536803336069015403853234292301379796397422598631853820344103233767429650594793758666755 : Int) = (606624799746918752655755480100200637131756764759979520692712942904361042113237982539701763188526369 : Int) * 3 * 606074413120845601112023005134617744764100459932132474199543951273448034411255809883531597919555585 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G027082P00LogY ^ 2) * q11EdgeS005G027082P00LogH2)) = N3.frac (606624799746918752655755480100200637131756764759979520692712942904361042113237982539701763188526369) (1818223239362536803336069015403853234292301379796397422598631853820344103233767429650594793758666755) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1818223239362536803336069015403853234292301379796397422598631853820344103233767429650594793758666755 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1818223239362536803336069015403853234292301379796397422598631853820344103233767429650594793758666755 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (606624799746918752655755480100200637131756764759979520692712942904361042113237982539701763188526369 : Int) * 1818223239362536803336069015403853234292301379796397422598631853820344103233767429650594793758666755 = (606624799746918752655755480100200637131756764759979520692712942904361042113237982539701763188526369 : Int) * 1818223239362536803336069015403853234292301379796397422598631853820344103233767429650594793758666755 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G027082P00LogY ^ 2) * q11EdgeS005G027082P00LogH2)) = q11EdgeS005G027082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G027082P00LogY ^ 2) 1 4 q11EdgeS005G027082P00LogH2 q11EdgeS005G027082P00LogH1 q11EdgeS005G027082P00LogH2_exact hBridge32
theorem q11EdgeS005G027082P00LogH0_exact : hsum (q11EdgeS005G027082P00LogY ^ 2) 0 6 = q11EdgeS005G027082P00LogH0 := by
  have hBridge1 : q11EdgeS005G027082P00LogY = N3.frac (-41152273839) (1058359353937) := by simp only [q11EdgeS005G027082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1058359353937 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1058359353937 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1120124522065944037399969 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-41152273839 : Int) * (-41152273839 : Int) * (1120124522065944037399969 : Int) = (1693509642120043797921 : Int) * 1058359353937 * 1058359353937 := by decide +kernel
  have hBridge6 : (q11EdgeS005G027082P00LogY * q11EdgeS005G027082P00LogY) = N3.frac (1693509642120043797921) (1120124522065944037399969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082P00LogY ^ 2) = (q11EdgeS005G027082P00LogY * q11EdgeS005G027082P00LogY) := pow_two q11EdgeS005G027082P00LogY
  have hBridge8 : (q11EdgeS005G027082P00LogY ^ 2) = N3.frac (1693509642120043797921) (1120124522065944037399969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082P00LogH0 = N3.frac (679221253982558216818175348884977308032578485699606745591187632465472591242141717380210129708711591759235436460438711403148) (678878812333384700947412741811967227433229182323728361860475559264273636115767314411196570010398542507737916209083372776865) := by simp only [q11EdgeS005G027082P00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G027082P00LogH1 = N3.frac (606624799746918752655755480100200637131756764759979520692712942904361042113237982539701763188526369) (1818223239362536803336069015403853234292301379796397422598631853820344103233767429650594793758666755) := by simp only [q11EdgeS005G027082P00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1120124522065944037399969 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1818223239362536803336069015403853234292301379796397422598631853820344103233767429650594793758666755 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (678878812333384700947412741811967227433229182323728361860475559264273636115767314411196570010398542507737916209083372776865 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1693509642120043797921 : Int) * (606624799746918752655755480100200637131756764759979520692712942904361042113237982539701763188526369 : Int) * (678878812333384700947412741811967227433229182323728361860475559264273636115767314411196570010398542507737916209083372776865 : Int) = (342441649173515870762607073010080599349303375878383730712073201198955126374402969013559698313049251497520251355338626283 : Int) * 1120124522065944037399969 * 1818223239362536803336069015403853234292301379796397422598631853820344103233767429650594793758666755 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G027082P00LogY ^ 2) * q11EdgeS005G027082P00LogH1) = N3.frac (342441649173515870762607073010080599349303375878383730712073201198955126374402969013559698313049251497520251355338626283) (678878812333384700947412741811967227433229182323728361860475559264273636115767314411196570010398542507737916209083372776865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (678878812333384700947412741811967227433229182323728361860475559264273636115767314411196570010398542507737916209083372776865 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (678878812333384700947412741811967227433229182323728361860475559264273636115767314411196570010398542507737916209083372776865 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 678878812333384700947412741811967227433229182323728361860475559264273636115767314411196570010398542507737916209083372776865 + (342441649173515870762607073010080599349303375878383730712073201198955126374402969013559698313049251497520251355338626283 : Int) * 1) * (678878812333384700947412741811967227433229182323728361860475559264273636115767314411196570010398542507737916209083372776865 : Int) = (679221253982558216818175348884977308032578485699606745591187632465472591242141717380210129708711591759235436460438711403148 : Int) * 1 * 678878812333384700947412741811967227433229182323728361860475559264273636115767314411196570010398542507737916209083372776865 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G027082P00LogY ^ 2) * q11EdgeS005G027082P00LogH1)) = N3.frac (679221253982558216818175348884977308032578485699606745591187632465472591242141717380210129708711591759235436460438711403148) (678878812333384700947412741811967227433229182323728361860475559264273636115767314411196570010398542507737916209083372776865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (678878812333384700947412741811967227433229182323728361860475559264273636115767314411196570010398542507737916209083372776865 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (678878812333384700947412741811967227433229182323728361860475559264273636115767314411196570010398542507737916209083372776865 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (679221253982558216818175348884977308032578485699606745591187632465472591242141717380210129708711591759235436460438711403148 : Int) * 678878812333384700947412741811967227433229182323728361860475559264273636115767314411196570010398542507737916209083372776865 = (679221253982558216818175348884977308032578485699606745591187632465472591242141717380210129708711591759235436460438711403148 : Int) * 678878812333384700947412741811967227433229182323728361860475559264273636115767314411196570010398542507737916209083372776865 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G027082P00LogY ^ 2) * q11EdgeS005G027082P00LogH1)) = q11EdgeS005G027082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G027082P00LogY ^ 2) 0 5 q11EdgeS005G027082P00LogH1 q11EdgeS005G027082P00LogH0 q11EdgeS005G027082P00LogH1_exact hBridge32
theorem q11EdgeS005G027082P00LogP0_exact : (q11EdgeS005G027082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G027082P00LogP0 := by
  have hBridge1 : q11EdgeS005G027082P00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G027082P00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G027082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G027082P00LogP1_exact : (q11EdgeS005G027082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G027082P00LogP1 := by
  have hBridge1 : q11EdgeS005G027082P00LogP1 = N3.frac (1693509642120043797921) (1120124522065944037399969) := by simp only [q11EdgeS005G027082P00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G027082P00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G027082P00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G027082P00LogY = N3.frac (-41152273839) (1058359353937) := by simp only [q11EdgeS005G027082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1058359353937 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1058359353937 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1120124522065944037399969 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-41152273839 : Int) * (-41152273839 : Int) * (1120124522065944037399969 : Int) = (1693509642120043797921 : Int) * 1058359353937 * 1058359353937 := by decide +kernel
  have hBridge8 : (q11EdgeS005G027082P00LogY * q11EdgeS005G027082P00LogY) = N3.frac (1693509642120043797921) (1120124522065944037399969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082P00LogY ^ 2) = (q11EdgeS005G027082P00LogY * q11EdgeS005G027082P00LogY) := pow_two q11EdgeS005G027082P00LogY
  have hBridge10 : (q11EdgeS005G027082P00LogY ^ 2) = N3.frac (1693509642120043797921) (1120124522065944037399969) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1120124522065944037399969 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1120124522065944037399969 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (1693509642120043797921 : Int) * (1120124522065944037399969 : Int) = (1693509642120043797921 : Int) * 1 * 1120124522065944037399969 := by decide +kernel
  have hBridge15 : (q11EdgeS005G027082P00LogP0 * (q11EdgeS005G027082P00LogY ^ 2)) = N3.frac (1693509642120043797921) (1120124522065944037399969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1120124522065944037399969 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1120124522065944037399969 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1693509642120043797921 : Int) * 1120124522065944037399969 = (1693509642120043797921 : Int) * 1120124522065944037399969 := by decide +kernel
  have hBridge19 : (q11EdgeS005G027082P00LogP0 * (q11EdgeS005G027082P00LogY ^ 2)) = q11EdgeS005G027082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082P00LogY ^ 2) 0 q11EdgeS005G027082P00LogP0 q11EdgeS005G027082P00LogP1 q11EdgeS005G027082P00LogP0_exact hBridge19
theorem q11EdgeS005G027082P00LogP2_exact : (q11EdgeS005G027082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G027082P00LogP2 := by
  have hBridge1 : q11EdgeS005G027082P00LogP2 = N3.frac (2867974907953558822497436621983297883922241) (1254678944933459550747129413948244510229681200961) := by simp only [q11EdgeS005G027082P00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G027082P00LogP1 = N3.frac (1693509642120043797921) (1120124522065944037399969) := by simp only [q11EdgeS005G027082P00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G027082P00LogY = N3.frac (-41152273839) (1058359353937) := by simp only [q11EdgeS005G027082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1058359353937 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1058359353937 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1120124522065944037399969 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-41152273839 : Int) * (-41152273839 : Int) * (1120124522065944037399969 : Int) = (1693509642120043797921 : Int) * 1058359353937 * 1058359353937 := by decide +kernel
  have hBridge8 : (q11EdgeS005G027082P00LogY * q11EdgeS005G027082P00LogY) = N3.frac (1693509642120043797921) (1120124522065944037399969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082P00LogY ^ 2) = (q11EdgeS005G027082P00LogY * q11EdgeS005G027082P00LogY) := pow_two q11EdgeS005G027082P00LogY
  have hBridge10 : (q11EdgeS005G027082P00LogY ^ 2) = N3.frac (1693509642120043797921) (1120124522065944037399969) := hBridge9.trans hBridge8
  have hInt11 : (1120124522065944037399969 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1120124522065944037399969 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1254678944933459550747129413948244510229681200961 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1693509642120043797921 : Int) * (1693509642120043797921 : Int) * (1254678944933459550747129413948244510229681200961 : Int) = (2867974907953558822497436621983297883922241 : Int) * 1120124522065944037399969 * 1120124522065944037399969 := by decide +kernel
  have hBridge15 : (q11EdgeS005G027082P00LogP1 * (q11EdgeS005G027082P00LogY ^ 2)) = N3.frac (2867974907953558822497436621983297883922241) (1254678944933459550747129413948244510229681200961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1254678944933459550747129413948244510229681200961 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1254678944933459550747129413948244510229681200961 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2867974907953558822497436621983297883922241 : Int) * 1254678944933459550747129413948244510229681200961 = (2867974907953558822497436621983297883922241 : Int) * 1254678944933459550747129413948244510229681200961 := by decide +kernel
  have hBridge19 : (q11EdgeS005G027082P00LogP1 * (q11EdgeS005G027082P00LogY ^ 2)) = q11EdgeS005G027082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082P00LogY ^ 2) 1 q11EdgeS005G027082P00LogP1 q11EdgeS005G027082P00LogP2 q11EdgeS005G027082P00LogP1_exact hBridge19
theorem q11EdgeS005G027082P00LogP3_exact : (q11EdgeS005G027082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G027082P00LogP3 := by
  have hBridge1 : q11EdgeS005G027082P00LogP3 = N3.frac (4856943159977696954406451030553293119770379789162430413481460961) (1405396653539794296356608779749480477530115722073924449768431979824170209) := by simp only [q11EdgeS005G027082P00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G027082P00LogP2 = N3.frac (2867974907953558822497436621983297883922241) (1254678944933459550747129413948244510229681200961) := by simp only [q11EdgeS005G027082P00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G027082P00LogY = N3.frac (-41152273839) (1058359353937) := by simp only [q11EdgeS005G027082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1058359353937 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1058359353937 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1120124522065944037399969 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-41152273839 : Int) * (-41152273839 : Int) * (1120124522065944037399969 : Int) = (1693509642120043797921 : Int) * 1058359353937 * 1058359353937 := by decide +kernel
  have hBridge8 : (q11EdgeS005G027082P00LogY * q11EdgeS005G027082P00LogY) = N3.frac (1693509642120043797921) (1120124522065944037399969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082P00LogY ^ 2) = (q11EdgeS005G027082P00LogY * q11EdgeS005G027082P00LogY) := pow_two q11EdgeS005G027082P00LogY
  have hBridge10 : (q11EdgeS005G027082P00LogY ^ 2) = N3.frac (1693509642120043797921) (1120124522065944037399969) := hBridge9.trans hBridge8
  have hInt11 : (1254678944933459550747129413948244510229681200961 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1120124522065944037399969 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1405396653539794296356608779749480477530115722073924449768431979824170209 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2867974907953558822497436621983297883922241 : Int) * (1693509642120043797921 : Int) * (1405396653539794296356608779749480477530115722073924449768431979824170209 : Int) = (4856943159977696954406451030553293119770379789162430413481460961 : Int) * 1254678944933459550747129413948244510229681200961 * 1120124522065944037399969 := by decide +kernel
  have hBridge15 : (q11EdgeS005G027082P00LogP2 * (q11EdgeS005G027082P00LogY ^ 2)) = N3.frac (4856943159977696954406451030553293119770379789162430413481460961) (1405396653539794296356608779749480477530115722073924449768431979824170209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1405396653539794296356608779749480477530115722073924449768431979824170209 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1405396653539794296356608779749480477530115722073924449768431979824170209 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4856943159977696954406451030553293119770379789162430413481460961 : Int) * 1405396653539794296356608779749480477530115722073924449768431979824170209 = (4856943159977696954406451030553293119770379789162430413481460961 : Int) * 1405396653539794296356608779749480477530115722073924449768431979824170209 := by decide +kernel
  have hBridge19 : (q11EdgeS005G027082P00LogP2 * (q11EdgeS005G027082P00LogY ^ 2)) = q11EdgeS005G027082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082P00LogY ^ 2) 2 q11EdgeS005G027082P00LogP2 q11EdgeS005G027082P00LogP3 q11EdgeS005G027082P00LogP2_exact hBridge19
theorem q11EdgeS005G027082P00LogP4_exact : (q11EdgeS005G027082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G027082P00LogP4 := by
  have hBridge1 : q11EdgeS005G027082P00LogP4 = N3.frac (8225280072651224200451505035304583651193920715039298130716538308101278935682134462081) (1574219254859339223667592221128877259127533662161383049868945327982981907561703402294887267323521) := by simp only [q11EdgeS005G027082P00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G027082P00LogP3 = N3.frac (4856943159977696954406451030553293119770379789162430413481460961) (1405396653539794296356608779749480477530115722073924449768431979824170209) := by simp only [q11EdgeS005G027082P00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G027082P00LogY = N3.frac (-41152273839) (1058359353937) := by simp only [q11EdgeS005G027082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1058359353937 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1058359353937 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1120124522065944037399969 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-41152273839 : Int) * (-41152273839 : Int) * (1120124522065944037399969 : Int) = (1693509642120043797921 : Int) * 1058359353937 * 1058359353937 := by decide +kernel
  have hBridge8 : (q11EdgeS005G027082P00LogY * q11EdgeS005G027082P00LogY) = N3.frac (1693509642120043797921) (1120124522065944037399969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082P00LogY ^ 2) = (q11EdgeS005G027082P00LogY * q11EdgeS005G027082P00LogY) := pow_two q11EdgeS005G027082P00LogY
  have hBridge10 : (q11EdgeS005G027082P00LogY ^ 2) = N3.frac (1693509642120043797921) (1120124522065944037399969) := hBridge9.trans hBridge8
  have hInt11 : (1405396653539794296356608779749480477530115722073924449768431979824170209 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1120124522065944037399969 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1574219254859339223667592221128877259127533662161383049868945327982981907561703402294887267323521 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4856943159977696954406451030553293119770379789162430413481460961 : Int) * (1693509642120043797921 : Int) * (1574219254859339223667592221128877259127533662161383049868945327982981907561703402294887267323521 : Int) = (8225280072651224200451505035304583651193920715039298130716538308101278935682134462081 : Int) * 1405396653539794296356608779749480477530115722073924449768431979824170209 * 1120124522065944037399969 := by decide +kernel
  have hBridge15 : (q11EdgeS005G027082P00LogP3 * (q11EdgeS005G027082P00LogY ^ 2)) = N3.frac (8225280072651224200451505035304583651193920715039298130716538308101278935682134462081) (1574219254859339223667592221128877259127533662161383049868945327982981907561703402294887267323521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1574219254859339223667592221128877259127533662161383049868945327982981907561703402294887267323521 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1574219254859339223667592221128877259127533662161383049868945327982981907561703402294887267323521 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8225280072651224200451505035304583651193920715039298130716538308101278935682134462081 : Int) * 1574219254859339223667592221128877259127533662161383049868945327982981907561703402294887267323521 = (8225280072651224200451505035304583651193920715039298130716538308101278935682134462081 : Int) * 1574219254859339223667592221128877259127533662161383049868945327982981907561703402294887267323521 := by decide +kernel
  have hBridge19 : (q11EdgeS005G027082P00LogP3 * (q11EdgeS005G027082P00LogY ^ 2)) = q11EdgeS005G027082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082P00LogY ^ 2) 3 q11EdgeS005G027082P00LogP3 q11EdgeS005G027082P00LogP4 q11EdgeS005G027082P00LogP3_exact hBridge19
theorem q11EdgeS005G027082P00LogP5_exact : (q11EdgeS005G027082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G027082P00LogP5 := by
  have hBridge1 : q11EdgeS005G027082P00LogP5 = N3.frac (13929591112172702545453336287332128087510886953211549161980907324009291757699557724431336990658001601133601) (1763321590476323898564708420290823967359036837204489251585650803283827626274720297171939142884152058461656925218398370849) := by simp only [q11EdgeS005G027082P00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G027082P00LogP4 = N3.frac (8225280072651224200451505035304583651193920715039298130716538308101278935682134462081) (1574219254859339223667592221128877259127533662161383049868945327982981907561703402294887267323521) := by simp only [q11EdgeS005G027082P00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G027082P00LogY = N3.frac (-41152273839) (1058359353937) := by simp only [q11EdgeS005G027082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1058359353937 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1058359353937 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1120124522065944037399969 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-41152273839 : Int) * (-41152273839 : Int) * (1120124522065944037399969 : Int) = (1693509642120043797921 : Int) * 1058359353937 * 1058359353937 := by decide +kernel
  have hBridge8 : (q11EdgeS005G027082P00LogY * q11EdgeS005G027082P00LogY) = N3.frac (1693509642120043797921) (1120124522065944037399969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082P00LogY ^ 2) = (q11EdgeS005G027082P00LogY * q11EdgeS005G027082P00LogY) := pow_two q11EdgeS005G027082P00LogY
  have hBridge10 : (q11EdgeS005G027082P00LogY ^ 2) = N3.frac (1693509642120043797921) (1120124522065944037399969) := hBridge9.trans hBridge8
  have hInt11 : (1574219254859339223667592221128877259127533662161383049868945327982981907561703402294887267323521 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1120124522065944037399969 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1763321590476323898564708420290823967359036837204489251585650803283827626274720297171939142884152058461656925218398370849 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (8225280072651224200451505035304583651193920715039298130716538308101278935682134462081 : Int) * (1693509642120043797921 : Int) * (1763321590476323898564708420290823967359036837204489251585650803283827626274720297171939142884152058461656925218398370849 : Int) = (13929591112172702545453336287332128087510886953211549161980907324009291757699557724431336990658001601133601 : Int) * 1574219254859339223667592221128877259127533662161383049868945327982981907561703402294887267323521 * 1120124522065944037399969 := by decide +kernel
  have hBridge15 : (q11EdgeS005G027082P00LogP4 * (q11EdgeS005G027082P00LogY ^ 2)) = N3.frac (13929591112172702545453336287332128087510886953211549161980907324009291757699557724431336990658001601133601) (1763321590476323898564708420290823967359036837204489251585650803283827626274720297171939142884152058461656925218398370849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1763321590476323898564708420290823967359036837204489251585650803283827626274720297171939142884152058461656925218398370849 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1763321590476323898564708420290823967359036837204489251585650803283827626274720297171939142884152058461656925218398370849 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (13929591112172702545453336287332128087510886953211549161980907324009291757699557724431336990658001601133601 : Int) * 1763321590476323898564708420290823967359036837204489251585650803283827626274720297171939142884152058461656925218398370849 = (13929591112172702545453336287332128087510886953211549161980907324009291757699557724431336990658001601133601 : Int) * 1763321590476323898564708420290823967359036837204489251585650803283827626274720297171939142884152058461656925218398370849 := by decide +kernel
  have hBridge19 : (q11EdgeS005G027082P00LogP4 * (q11EdgeS005G027082P00LogY ^ 2)) = q11EdgeS005G027082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082P00LogY ^ 2) 4 q11EdgeS005G027082P00LogP4 q11EdgeS005G027082P00LogP5 q11EdgeS005G027082P00LogP4_exact hBridge19
theorem q11EdgeS005G027082P00LogP6_exact : (q11EdgeS005G027082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G027082P00LogP6 := by
  have hBridge1 : q11EdgeS005G027082P00LogP6 = N3.frac (23589896859254136350514985811284283991190461211583806488870488962682346624118929036747664763933299658317592832709018442967043521) (1975139753780852604107514029359794469771082248273382028064117268599722276919655330180727863531031478599343655785301302781573613148683755403103681) := by simp only [q11EdgeS005G027082P00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G027082P00LogP5 = N3.frac (13929591112172702545453336287332128087510886953211549161980907324009291757699557724431336990658001601133601) (1763321590476323898564708420290823967359036837204489251585650803283827626274720297171939142884152058461656925218398370849) := by simp only [q11EdgeS005G027082P00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G027082P00LogY = N3.frac (-41152273839) (1058359353937) := by simp only [q11EdgeS005G027082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1058359353937 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1058359353937 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1120124522065944037399969 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-41152273839 : Int) * (-41152273839 : Int) * (1120124522065944037399969 : Int) = (1693509642120043797921 : Int) * 1058359353937 * 1058359353937 := by decide +kernel
  have hBridge8 : (q11EdgeS005G027082P00LogY * q11EdgeS005G027082P00LogY) = N3.frac (1693509642120043797921) (1120124522065944037399969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082P00LogY ^ 2) = (q11EdgeS005G027082P00LogY * q11EdgeS005G027082P00LogY) := pow_two q11EdgeS005G027082P00LogY
  have hBridge10 : (q11EdgeS005G027082P00LogY ^ 2) = N3.frac (1693509642120043797921) (1120124522065944037399969) := hBridge9.trans hBridge8
  have hInt11 : (1763321590476323898564708420290823967359036837204489251585650803283827626274720297171939142884152058461656925218398370849 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1120124522065944037399969 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1975139753780852604107514029359794469771082248273382028064117268599722276919655330180727863531031478599343655785301302781573613148683755403103681 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (13929591112172702545453336287332128087510886953211549161980907324009291757699557724431336990658001601133601 : Int) * (1693509642120043797921 : Int) * (1975139753780852604107514029359794469771082248273382028064117268599722276919655330180727863531031478599343655785301302781573613148683755403103681 : Int) = (23589896859254136350514985811284283991190461211583806488870488962682346624118929036747664763933299658317592832709018442967043521 : Int) * 1763321590476323898564708420290823967359036837204489251585650803283827626274720297171939142884152058461656925218398370849 * 1120124522065944037399969 := by decide +kernel
  have hBridge15 : (q11EdgeS005G027082P00LogP5 * (q11EdgeS005G027082P00LogY ^ 2)) = N3.frac (23589896859254136350514985811284283991190461211583806488870488962682346624118929036747664763933299658317592832709018442967043521) (1975139753780852604107514029359794469771082248273382028064117268599722276919655330180727863531031478599343655785301302781573613148683755403103681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1975139753780852604107514029359794469771082248273382028064117268599722276919655330180727863531031478599343655785301302781573613148683755403103681 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1975139753780852604107514029359794469771082248273382028064117268599722276919655330180727863531031478599343655785301302781573613148683755403103681 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (23589896859254136350514985811284283991190461211583806488870488962682346624118929036747664763933299658317592832709018442967043521 : Int) * 1975139753780852604107514029359794469771082248273382028064117268599722276919655330180727863531031478599343655785301302781573613148683755403103681 = (23589896859254136350514985811284283991190461211583806488870488962682346624118929036747664763933299658317592832709018442967043521 : Int) * 1975139753780852604107514029359794469771082248273382028064117268599722276919655330180727863531031478599343655785301302781573613148683755403103681 := by decide +kernel
  have hBridge19 : (q11EdgeS005G027082P00LogP5 * (q11EdgeS005G027082P00LogY ^ 2)) = q11EdgeS005G027082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082P00LogY ^ 2) 5 q11EdgeS005G027082P00LogP5 q11EdgeS005G027082P00LogP6 q11EdgeS005G027082P00LogP5_exact hBridge19
def q11EdgeS005G027082P00LogPositive : QI := ⟨((-847671317497 : Rat) / 1099511627776), ((-847671317495 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G027082P00LogPositive_exact : logPos q11EdgeS005G027082P00LogArgument q11EdgeS005G027082P00LogK = q11EdgeS005G027082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G027082P00LogArgument q11EdgeS005G027082P00LogK q11EdgeS005G027082P00LogDown q11EdgeS005G027082P00LogUp q11EdgeS005G027082P00LogY q11EdgeS005G027082P00LogH0 q11EdgeS005G027082P00LogP6 q11EdgeS005G027082P00LogPositive
    q11EdgeS005G027082P00LogDown_exact q11EdgeS005G027082P00LogUp_exact q11EdgeS005G027082P00LogY_exact q11EdgeS005G027082P00LogH0_exact q11EdgeS005G027082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G027082P00LogDown = N3.frac (508603540049) (549755813888) := by simp only [q11EdgeS005G027082P00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G027082P00LogUp = N3.frac (1017207080099) (1099511627776) := by simp only [q11EdgeS005G027082P00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G027082P00LogY = N3.frac (-41152273839) (1058359353937) := by simp only [q11EdgeS005G027082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G027082P00LogH0 = N3.frac (679221253982558216818175348884977308032578485699606745591187632465472591242141717380210129708711591759235436460438711403148) (678878812333384700947412741811967227433229182323728361860475559264273636115767314411196570010398542507737916209083372776865) := by simp only [q11EdgeS005G027082P00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G027082P00LogP6 = N3.frac (23589896859254136350514985811284283991190461211583806488870488962682346624118929036747664763933299658317592832709018442967043521) (1975139753780852604107514029359794469771082248273382028064117268599722276919655330180727863531031478599343655785301302781573613148683755403103681) := by simp only [q11EdgeS005G027082P00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (508603540049 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G027082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1058359353937 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-41152273839 : Int) * 1 < (0 : Int) * 1058359353937 := by decide +kernel
  have hBridge16 : q11EdgeS005G027082P00LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G027082P00LogY) = N3.frac (41152273839) (1058359353937) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-41152273839) (1058359353937))
  have hInt18 : (1058359353937 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (678878812333384700947412741811967227433229182323728361860475559264273636115767314411196570010398542507737916209083372776865 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (718497741222678899551183701235795421561249580209795929443736264238515400565065325019255551395315790820375932822364118623091775060267505 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-41152273839 : Int) * (679221253982558216818175348884977308032578485699606745591187632465472591242141717380210129708711591759235436460438711403148 : Int) * (718497741222678899551183701235795421561249580209795929443736264238515400565065325019255551395315790820375932822364118623091775060267505 : Int) = (-27951499041159205068261087229633949493457724176770162289180159396449214787345529110476152937134608727949632438492658741738638422645172 : Int) * 1058359353937 * 678878812333384700947412741811967227433229182323728361860475559264273636115767314411196570010398542507737916209083372776865 := by decide +kernel
  have hBridge22 : (q11EdgeS005G027082P00LogY * q11EdgeS005G027082P00LogH0) = N3.frac (-27951499041159205068261087229633949493457724176770162289180159396449214787345529110476152937134608727949632438492658741738638422645172) (718497741222678899551183701235795421561249580209795929443736264238515400565065325019255551395315790820375932822364118623091775060267505) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (718497741222678899551183701235795421561249580209795929443736264238515400565065325019255551395315790820375932822364118623091775060267505 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (718497741222678899551183701235795421561249580209795929443736264238515400565065325019255551395315790820375932822364118623091775060267505 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-27951499041159205068261087229633949493457724176770162289180159396449214787345529110476152937134608727949632438492658741738638422645172 : Int) * (718497741222678899551183701235795421561249580209795929443736264238515400565065325019255551395315790820375932822364118623091775060267505 : Int) = (-55902998082318410136522174459267898986915448353540324578360318792898429574691058220952305874269217455899264876985317483477276845290344 : Int) * 1 * 718497741222678899551183701235795421561249580209795929443736264238515400565065325019255551395315790820375932822364118623091775060267505 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G027082P00LogY * q11EdgeS005G027082P00LogH0)) = N3.frac (-55902998082318410136522174459267898986915448353540324578360318792898429574691058220952305874269217455899264876985317483477276845290344) (718497741222678899551183701235795421561249580209795929443736264238515400565065325019255551395315790820375932822364118623091775060267505) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1058359353937 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1975139753780852604107514029359794469771082248273382028064117268599722276919655330180727863531031478599343655785301302781573613148683755403103681 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2090407633746788415164252580600395724750028084567906036975925955207407165658313021706793559095116779241611193209171199192790670240247707690355744827786542097 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (41152273839 : Int) * (23589896859254136350514985811284283991190461211583806488870488962682346624118929036747664763933299658317592832709018442967043521 : Int) * (2090407633746788415164252580600395724750028084567906036975925955207407165658313021706793559095116779241611193209171199192790670240247707690355744827786542097 : Int) = (970777895385792260389836784779170431082513723383804523527983467598130980246859369823648394309154438269930714282945243169881178628422747119 : Int) * 1058359353937 * 1975139753780852604107514029359794469771082248273382028064117268599722276919655330180727863531031478599343655785301302781573613148683755403103681 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G027082P00LogY) * q11EdgeS005G027082P00LogP6) = N3.frac (970777895385792260389836784779170431082513723383804523527983467598130980246859369823648394309154438269930714282945243169881178628422747119) (2090407633746788415164252580600395724750028084567906036975925955207407165658313021706793559095116779241611193209171199192790670240247707690355744827786542097) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1058359353937 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1058359353937 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (1120124522065944037399969 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-41152273839 : Int) * (-41152273839 : Int) * (1120124522065944037399969 : Int) = (1693509642120043797921 : Int) * 1058359353937 * 1058359353937 := by decide +kernel
  have hBridge37 : (q11EdgeS005G027082P00LogY * q11EdgeS005G027082P00LogY) = N3.frac (1693509642120043797921) (1120124522065944037399969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G027082P00LogY ^ 2) = (q11EdgeS005G027082P00LogY * q11EdgeS005G027082P00LogY) := pow_two q11EdgeS005G027082P00LogY
  have hBridge39 : (q11EdgeS005G027082P00LogY ^ 2) = N3.frac (1693509642120043797921) (1120124522065944037399969) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1120124522065944037399969 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1120124522065944037399969 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 1120124522065944037399969 - (1693509642120043797921 : Int) * 1) * (1120124522065944037399969 : Int) = (1118431012423823993602048 : Int) * 1 * 1120124522065944037399969 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G027082P00LogY ^ 2)) = N3.frac (1118431012423823993602048) (1120124522065944037399969) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2090407633746788415164252580600395724750028084567906036975925955207407165658313021706793559095116779241611193209171199192790670240247707690355744827786542097 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (1120124522065944037399969 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (2087247158804964833909411257774847517436311384512811654014117462003948002363076922543233943035275819386456080350265642248863352228920617164053523659042586624 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (1118431012423823993602048 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (970777895385792260389836784779170431082513723383804523527983467598130980246859369823648394309154438269930714282945243169881178628422747119 : Int) * 1120124522065944037399969 * (2087247158804964833909411257774847517436311384512811654014117462003948002363076922543233943035275819386456080350265642248863352228920617164053523659042586624 : Int) = (970777895385792260389836784779170431082513723383804523527983467598130980246859369823648394309154438269930714282945243169881178628422747119 : Int) * 2090407633746788415164252580600395724750028084567906036975925955207407165658313021706793559095116779241611193209171199192790670240247707690355744827786542097 * (1118431012423823993602048 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G027082P00LogY) * q11EdgeS005G027082P00LogP6) / ((1 : Rat) - (q11EdgeS005G027082P00LogY ^ 2))) = N3.frac (970777895385792260389836784779170431082513723383804523527983467598130980246859369823648394309154438269930714282945243169881178628422747119) (2087247158804964833909411257774847517436311384512811654014117462003948002363076922543233943035275819386456080350265642248863352228920617164053523659042586624) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (2087247158804964833909411257774847517436311384512811654014117462003948002363076922543233943035275819386456080350265642248863352228920617164053523659042586624 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (1043623579402482416954705628887423758718155692256405827007058731001974001181538461271616971517637909693228040175132821124431676114460308582026761829521293312 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (970777895385792260389836784779170431082513723383804523527983467598130980246859369823648394309154438269930714282945243169881178628422747119 : Int) * (1043623579402482416954705628887423758718155692256405827007058731001974001181538461271616971517637909693228040175132821124431676114460308582026761829521293312 : Int) = (970777895385792260389836784779170431082513723383804523527983467598130980246859369823648394309154438269930714282945243169881178628422747119 : Int) * 1 * 2087247158804964833909411257774847517436311384512811654014117462003948002363076922543233943035275819386456080350265642248863352228920617164053523659042586624 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G027082P00LogY) * q11EdgeS005G027082P00LogP6) / ((1 : Rat) - (q11EdgeS005G027082P00LogY ^ 2)))) = N3.frac (970777895385792260389836784779170431082513723383804523527983467598130980246859369823648394309154438269930714282945243169881178628422747119) (1043623579402482416954705628887423758718155692256405827007058731001974001181538461271616971517637909693228040175132821124431676114460308582026761829521293312) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-1 : Rat) = N3.frac (-1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-1 : Int)
  have hBridge61 : (q11EdgeS005G027082P00LogK : Rat) = (-1 : Rat) := by simp only [q11EdgeS005G027082P00LogK, Int.cast_ofNat, Int.cast_neg, Int.cast_one]
  have hBridge62 : (q11EdgeS005G027082P00LogK : Rat) = N3.frac (-1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (-1 : Int) * 1 < (0 : Int) * 1 := by decide +kernel
  have hBridge66 : (q11EdgeS005G027082P00LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((1017207080099 : Int) * 549755813888 - (508603540049 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge71 : (q11EdgeS005G027082P00LogUp - q11EdgeS005G027082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1017207080098 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (508603540049 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 549755813888 * (1017207080098 : Int) = (1 : Int) * 1099511627776 * (508603540049 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G027082P00LogUp - q11EdgeS005G027082P00LogDown) / q11EdgeS005G027082P00LogDown) = N3.frac (1) (1017207080098) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (718497741222678899551183701235795421561249580209795929443736264238515400565065325019255551395315790820375932822364118623091775060267505 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (1043623579402482416954705628887423758718155692256405827007058731001974001181538461271616971517637909693228040175132821124431676114460308582026761829521293312 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (36526825279086884593414697011059831555135449228974203945247055585069090041353846144506594003117326839262981406129648739355108664006110800370936664033245265920 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-55902998082318410136522174459267898986915448353540324578360318792898429574691058220952305874269217455899264876985317483477276845290344 : Int) * 1043623579402482416954705628887423758718155692256405827007058731001974001181538461271616971517637909693228040175132821124431676114460308582026761829521293312 - (970777895385792260389836784779170431082513723383804523527983467598130980246859369823648394309154438269930714282945243169881178628422747119 : Int) * 718497741222678899551183701235795421561249580209795929443736264238515400565065325019255551395315790820375932822364118623091775060267505) * (36526825279086884593414697011059831555135449228974203945247055585069090041353846144506594003117326839262981406129648739355108664006110800370936664033245265920 : Int) = (-2841983942851566882013470575405260310975744674302434139017126343335565870649615707198783255361693870993489697754919240311420258992245069644843634202839468461 : Int) * 718497741222678899551183701235795421561249580209795929443736264238515400565065325019255551395315790820375932822364118623091775060267505 * 1043623579402482416954705628887423758718155692256405827007058731001974001181538461271616971517637909693228040175132821124431676114460308582026761829521293312 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G027082P00LogY * q11EdgeS005G027082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G027082P00LogY) * q11EdgeS005G027082P00LogP6) / ((1 : Rat) - (q11EdgeS005G027082P00LogY ^ 2))))) = N3.frac (-2841983942851566882013470575405260310975744674302434139017126343335565870649615707198783255361693870993489697754919240311420258992245069644843634202839468461) (36526825279086884593414697011059831555135449228974203945247055585069090041353846144506594003117326839262981406129648739355108664006110800370936664033245265920) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (-1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G027082P00LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (36526825279086884593414697011059831555135449228974203945247055585069090041353846144506594003117326839262981406129648739355108664006110800370936664033245265920 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (3483469512852371653882474614244444995416207240006847757839875753886136058936485876513156318961842235494897976506199716506491533661471443211644808200192000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-2841983942851566882013470575405260310975744674302434139017126343335565870649615707198783255361693870993489697754919240311420258992245069644843634202839468461 : Int) * 500000000000000000000 + (-346573590279972654709 : Int) * 36526825279086884593414697011059831555135449228974203945247055585069090041353846144506594003117326839262981406129648739355108664006110800370936664033245265920) * (3483469512852371653882474614244444995416207240006847757839875753886136058936485876513156318961842235494897976506199716506491533661471443211644808200192000000000000000000000 : Int) = (-2685589780793798293674454133733850575231505677571330751593436001233201466371066492894266431335209970358254754197527509013597081491803953965703549231775914220654901300836381 : Int) * 36526825279086884593414697011059831555135449228974203945247055585069090041353846144506594003117326839262981406129648739355108664006110800370936664033245265920 * 500000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G027082P00LogY * q11EdgeS005G027082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G027082P00LogY) * q11EdgeS005G027082P00LogP6) / ((1 : Rat) - (q11EdgeS005G027082P00LogY ^ 2))))) + ((q11EdgeS005G027082P00LogK : Rat) * L2.hi)) = N3.frac (-2685589780793798293674454133733850575231505677571330751593436001233201466371066492894266431335209970358254754197527509013597081491803953965703549231775914220654901300836381) (3483469512852371653882474614244444995416207240006847757839875753886136058936485876513156318961842235494897976506199716506491533661471443211644808200192000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (718497741222678899551183701235795421561249580209795929443736264238515400565065325019255551395315790820375932822364118623091775060267505 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (1043623579402482416954705628887423758718155692256405827007058731001974001181538461271616971517637909693228040175132821124431676114460308582026761829521293312 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (36526825279086884593414697011059831555135449228974203945247055585069090041353846144506594003117326839262981406129648739355108664006110800370936664033245265920 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-55902998082318410136522174459267898986915448353540324578360318792898429574691058220952305874269217455899264876985317483477276845290344 : Int) * 1043623579402482416954705628887423758718155692256405827007058731001974001181538461271616971517637909693228040175132821124431676114460308582026761829521293312 + (970777895385792260389836784779170431082513723383804523527983467598130980246859369823648394309154438269930714282945243169881178628422747119 : Int) * 718497741222678899551183701235795421561249580209795929443736264238515400565065325019255551395315790820375932822364118623091775060267505) * (36526825279086884593414697011059831555135449228974203945247055585069090041353846144506594003117326839262981406129648739355108664006110800370936664033245265920 : Int) = (-2841983942851566814059017898399802083687169739760503963241165706469249223690772975329614638081537983338102096114108561416270259186078047753161130213247170131 : Int) * 718497741222678899551183701235795421561249580209795929443736264238515400565065325019255551395315790820375932822364118623091775060267505 * 1043623579402482416954705628887423758718155692256405827007058731001974001181538461271616971517637909693228040175132821124431676114460308582026761829521293312 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G027082P00LogY * q11EdgeS005G027082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G027082P00LogY) * q11EdgeS005G027082P00LogP6) / ((1 : Rat) - (q11EdgeS005G027082P00LogY ^ 2))))) = N3.frac (-2841983942851566814059017898399802083687169739760503963241165706469249223690772975329614638081537983338102096114108561416270259186078047753161130213247170131) (36526825279086884593414697011059831555135449228974203945247055585069090041353846144506594003117326839262981406129648739355108664006110800370936664033245265920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (36526825279086884593414697011059831555135449228974203945247055585069090041353846144506594003117326839262981406129648739355108664006110800370936664033245265920 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1017207080098 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (36526825279086884593414697011059831555135449228974203945247055585069090041353846144506594003117326839262981406129648739355108664006110800370936664033245265920 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-2841983942851566814059017898399802083687169739760503963241165706469249223690772975329614638081537983338102096114108561416270259186078047753161130213247170131 : Int) * 1017207080098 + (1 : Int) * 36526825279086884593414697011059831555135449228974203945247055585069090041353846144506594003117326839262981406129648739355108664006110800370936664033245265920) * (36526825279086884593414697011059831555135449228974203945247055585069090041353846144506594003117326839262981406129648739355108664006110800370936664033245265920 : Int) = (-2841983942815657876740603039611943429724743835816915888094753461107273709777130642366481017821915430162720819149269095037826077462266629870508768171222251091 : Int) * 36526825279086884593414697011059831555135449228974203945247055585069090041353846144506594003117326839262981406129648739355108664006110800370936664033245265920 * 1017207080098 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G027082P00LogY * q11EdgeS005G027082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G027082P00LogY) * q11EdgeS005G027082P00LogP6) / ((1 : Rat) - (q11EdgeS005G027082P00LogY ^ 2))))) + ((q11EdgeS005G027082P00LogUp - q11EdgeS005G027082P00LogDown) / q11EdgeS005G027082P00LogDown)) = N3.frac (-2841983942815657876740603039611943429724743835816915888094753461107273709777130642366481017821915430162720819149269095037826077462266629870508768171222251091) (36526825279086884593414697011059831555135449228974203945247055585069090041353846144506594003117326839262981406129648739355108664006110800370936664033245265920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (-1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G027082P00LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (36526825279086884593414697011059831555135449228974203945247055585069090041353846144506594003117326839262981406129648739355108664006110800370936664033245265920 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (3483469512852371653882474614244444995416207240006847757839875753886136058936485876513156318961842235494897976506199716506491533661471443211644808200192000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-2841983942815657876740603039611943429724743835816915888094753461107273709777130642366481017821915430162720819149269095037826077462266629870508768171222251091 : Int) * 1000000000000000000000 + (-693147180559945309417 : Int) * 36526825279086884593414697011059831555135449228974203945247055585069090041353846144506594003117326839262981406129648739355108664006110800370936664033245265920) * (3483469512852371653882474614244444995416207240006847757839875753886136058936485876513156318961842235494897976506199716506491533661471443211644808200192000000000000000000000 : Int) = (-2685589780790373744065327626826158260526189559760454088149154582293871712035879332362519440408359433346605100513982637481838089970339788419888083810516670429993000144979939 : Int) * 36526825279086884593414697011059831555135449228974203945247055585069090041353846144506594003117326839262981406129648739355108664006110800370936664033245265920 * 1000000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G027082P00LogY * q11EdgeS005G027082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G027082P00LogY) * q11EdgeS005G027082P00LogP6) / ((1 : Rat) - (q11EdgeS005G027082P00LogY ^ 2))))) + ((q11EdgeS005G027082P00LogUp - q11EdgeS005G027082P00LogDown) / q11EdgeS005G027082P00LogDown)) + ((q11EdgeS005G027082P00LogK : Rat) * L2.lo)) = N3.frac (-2685589780790373744065327626826158260526189559760454088149154582293871712035879332362519440408359433346605100513982637481838089970339788419888083810516670429993000144979939) (3483469512852371653882474614244444995416207240006847757839875753886136058936485876513156318961842235494897976506199716506491533661471443211644808200192000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (3483469512852371653882474614244444995416207240006847757839875753886136058936485876513156318961842235494897976506199716506491533661471443211644808200192000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (-847671317497 : Int) * 3483469512852371653882474614244444995416207240006847757839875753886136058936485876513156318961842235494897976506199716506491533661471443211644808200192000000000000000000000 ≤ (-2685589780793798293674454133733850575231505677571330751593436001233201466371066492894266431335209970358254754197527509013597081491803953965703549231775914220654901300836381 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (-2685589780793798293674454133733850575231505677571330751593436001233201466371066492894266431335209970358254754197527509013597081491803953965703549231775914220654901300836381 : Int) * 1099511627776 < ((-847671317497 : Int)+1) * 3483469512852371653882474614244444995416207240006847757839875753886136058936485876513156318961842235494897976506199716506491533661471443211644808200192000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G027082P00LogY * q11EdgeS005G027082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G027082P00LogY) * q11EdgeS005G027082P00LogP6) / ((1 : Rat) - (q11EdgeS005G027082P00LogY ^ 2))))) + ((q11EdgeS005G027082P00LogK : Rat) * L2.hi))) = N3.frac (-847671317497) 1099511627776 := root129_rdn_cert (-847671317497 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (3483469512852371653882474614244444995416207240006847757839875753886136058936485876513156318961842235494897976506199716506491533661471443211644808200192000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((-847671317495 : Int)-1) * 3483469512852371653882474614244444995416207240006847757839875753886136058936485876513156318961842235494897976506199716506491533661471443211644808200192000000000000000000000 < (-2685589780790373744065327626826158260526189559760454088149154582293871712035879332362519440408359433346605100513982637481838089970339788419888083810516670429993000144979939 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (-2685589780790373744065327626826158260526189559760454088149154582293871712035879332362519440408359433346605100513982637481838089970339788419888083810516670429993000144979939 : Int) * 1099511627776 ≤ (-847671317495 : Int) * 3483469512852371653882474614244444995416207240006847757839875753886136058936485876513156318961842235494897976506199716506491533661471443211644808200192000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G027082P00LogY * q11EdgeS005G027082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G027082P00LogY) * q11EdgeS005G027082P00LogP6) / ((1 : Rat) - (q11EdgeS005G027082P00LogY ^ 2))))) + ((q11EdgeS005G027082P00LogUp - q11EdgeS005G027082P00LogDown) / q11EdgeS005G027082P00LogDown)) + ((q11EdgeS005G027082P00LogK : Rat) * L2.lo))) = N3.frac (-847671317495) 1099511627776 := root129_rup_cert (-847671317495 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G027082P00LogPositive.lo = N3.frac (-847671317497) (1099511627776) := by simp only [q11EdgeS005G027082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G027082P00LogPositive.hi = N3.frac (-847671317495) (1099511627776) := by simp only [q11EdgeS005G027082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (-847671317497 : Int) * 1099511627776 = (-847671317497 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G027082P00LogY * q11EdgeS005G027082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G027082P00LogY) * q11EdgeS005G027082P00LogP6) / ((1 : Rat) - (q11EdgeS005G027082P00LogY ^ 2))))) + ((q11EdgeS005G027082P00LogK : Rat) * L2.hi))) = q11EdgeS005G027082P00LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (-847671317495 : Int) * 1099511627776 = (-847671317495 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G027082P00LogY * q11EdgeS005G027082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G027082P00LogY) * q11EdgeS005G027082P00LogP6) / ((1 : Rat) - (q11EdgeS005G027082P00LogY ^ 2))))) + ((q11EdgeS005G027082P00LogUp - q11EdgeS005G027082P00LogDown) / q11EdgeS005G027082P00LogDown)) + ((q11EdgeS005G027082P00LogK : Rat) * L2.lo))) = q11EdgeS005G027082P00LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G027082P00LogValue : QI := ⟨((-847671317497 : Rat) / 1099511627776), ((-847671317495 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G027082P00LogValue_exact : logI q11EdgeS005G027082P00LogArgument = q11EdgeS005G027082P00LogValue := by
  refine q11LogI082_exact q11EdgeS005G027082P00LogArgument q11EdgeS005G027082P00LogK q11EdgeS005G027082P00LogPositive q11EdgeS005G027082P00LogValue q11EdgeS005G027082P00LogK_exact q11EdgeS005G027082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G027082P00LogArgument = N3.frac (86883555435029612351004598345554928080160321) (187827004613660638359783856482271908025000000) := by simp only [q11EdgeS005G027082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (187827004613660638359783856482271908025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 187827004613660638359783856482271908025000000 < (86883555435029612351004598345554928080160321 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G027082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G027082P00LogPositive.lo = N3.frac (-847671317497) (1099511627776) := by simp only [q11EdgeS005G027082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G027082P00LogPositive.hi = N3.frac (-847671317495) (1099511627776) := by simp only [q11EdgeS005G027082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G027082P00LogValue.lo = N3.frac (-847671317497) (1099511627776) := by simp only [q11EdgeS005G027082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G027082P00LogValue.hi = N3.frac (-847671317495) (1099511627776) := by simp only [q11EdgeS005G027082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-847671317497 : Int) * 1099511627776 = (-847671317497 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G027082P00LogPositive.lo = q11EdgeS005G027082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-847671317495 : Int) * 1099511627776 = (-847671317495 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G027082P00LogPositive.hi = q11EdgeS005G027082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G027082P00AtanMagnitude : Rat := ((2288990702349024665889 : Rat) / 9035711206075000000000)
def q11EdgeS005G027082P00AtanReduced : Rat := ((2288990702349024665889 : Rat) / 9035711206075000000000)
def q11EdgeS005G027082P00AtanRatio : Rat := ((120251603321098663556 : Rat) / 38431835526649024665889)
def q11EdgeS005G027082P00AtanDown : Rat := ((860081455 : Rat) / 274877906944)
def q11EdgeS005G027082P00AtanUp : Rat := ((3440325821 : Rat) / 1099511627776)
def q11EdgeS005G027082P00AtanIndex : Nat := 1
theorem q11EdgeS005G027082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G027082P00AtanArgument = q11EdgeS005G027082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS005G027082P00AtanArgument = N3.frac (-2288990702349024665889) (9035711206075000000000) := by simp only [q11EdgeS005G027082P00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (9035711206075000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-2288990702349024665889 : Int) * 1 < (0 : Int) * 9035711206075000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G027082P00AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G027082P00AtanArgument) = N3.frac (2288990702349024665889) (9035711206075000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-2288990702349024665889) (9035711206075000000000))
  have hBridge8 : q11EdgeS005G027082P00AtanMagnitude = N3.frac (2288990702349024665889) (9035711206075000000000) := by simp only [q11EdgeS005G027082P00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (9035711206075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (9035711206075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (2288990702349024665889 : Int) * 9035711206075000000000 = (2288990702349024665889 : Int) * 9035711206075000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G027082P00AtanArgument) = q11EdgeS005G027082P00AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G027082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS005G027082P00AtanMagnitude = q11EdgeS005G027082P00AtanReduced := by
  have hBridge1 : q11EdgeS005G027082P00AtanMagnitude = N3.frac (2288990702349024665889) (9035711206075000000000) := by simp only [q11EdgeS005G027082P00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (9035711206075000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (2288990702349024665889 : Int) * 1 ≤ (1 : Int) * 9035711206075000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G027082P00AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G027082P00AtanReduced = N3.frac (2288990702349024665889) (9035711206075000000000) := by simp only [q11EdgeS005G027082P00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (9035711206075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (9035711206075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2288990702349024665889 : Int) * 9035711206075000000000 = (2288990702349024665889 : Int) * 9035711206075000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G027082P00AtanMagnitude = q11EdgeS005G027082P00AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G027082P00AtanIndex_exact : atIdx q11EdgeS005G027082P00AtanReduced = q11EdgeS005G027082P00AtanIndex := by
  have hBridge1 : q11EdgeS005G027082P00AtanReduced = N3.frac (2288990702349024665889) (9035711206075000000000) := by simp only [q11EdgeS005G027082P00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt12 : (1 : Int) * 9035711206075000000000 ≤ (2288990702349024665889 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G027082P00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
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
  have hInt24 : (2288990702349024665889 : Int) * 8 < (3 : Int) * 9035711206075000000000 := by decide +kernel
  have hBridge25 : q11EdgeS005G027082P00AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G027082P00AtanIndex]
theorem q11EdgeS005G027082P00AtanRatio_exact : (q11EdgeS005G027082P00AtanReduced - (q11EdgeS005G027082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS005G027082P00AtanReduced * ((q11EdgeS005G027082P00AtanIndex : Rat) / 4)) = q11EdgeS005G027082P00AtanRatio := by
  have hBridge1 : q11EdgeS005G027082P00AtanReduced = N3.frac (2288990702349024665889) (9035711206075000000000) := by simp only [q11EdgeS005G027082P00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G027082P00AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G027082P00AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G027082P00AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G027082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (9035711206075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9035711206075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((2288990702349024665889 : Int) * 4 - (1 : Int) * 9035711206075000000000) * (9035711206075000000000 : Int) = (30062900830274665889 : Int) * 9035711206075000000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G027082P00AtanReduced - ((q11EdgeS005G027082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (30062900830274665889) (9035711206075000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (9035711206075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (36142844824300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2288990702349024665889 : Int) * (1 : Int) * (36142844824300000000000 : Int) = (2288990702349024665889 : Int) * 9035711206075000000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G027082P00AtanReduced * ((q11EdgeS005G027082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (2288990702349024665889) (36142844824300000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (36142844824300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (36142844824300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 36142844824300000000000 + (2288990702349024665889 : Int) * 1) * (36142844824300000000000 : Int) = (38431835526649024665889 : Int) * 1 * 36142844824300000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G027082P00AtanReduced * ((q11EdgeS005G027082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (38431835526649024665889) (36142844824300000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (9035711206075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (36142844824300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (38431835526649024665889 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (38431835526649024665889 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (30062900830274665889 : Int) * 36142844824300000000000 * (38431835526649024665889 : Int) = (120251603321098663556 : Int) * 9035711206075000000000 * (38431835526649024665889 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G027082P00AtanReduced - ((q11EdgeS005G027082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G027082P00AtanReduced * ((q11EdgeS005G027082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (120251603321098663556) (38431835526649024665889) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G027082P00AtanRatio = N3.frac (120251603321098663556) (38431835526649024665889) := by simp only [q11EdgeS005G027082P00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (38431835526649024665889 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (38431835526649024665889 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (120251603321098663556 : Int) * 38431835526649024665889 = (120251603321098663556 : Int) * 38431835526649024665889 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G027082P00AtanReduced - ((q11EdgeS005G027082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G027082P00AtanReduced * ((q11EdgeS005G027082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G027082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G027082P00AtanDown_exact : rdn q11EdgeS005G027082P00AtanRatio = q11EdgeS005G027082P00AtanDown := by
  have hBridge1 : q11EdgeS005G027082P00AtanRatio = N3.frac (120251603321098663556) (38431835526649024665889) := by simp only [q11EdgeS005G027082P00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (38431835526649024665889 : Nat) := by decide +kernel
  have hInt3 : (3440325820 : Int) * 38431835526649024665889 ≤ (120251603321098663556 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (120251603321098663556 : Int) * 1099511627776 < ((3440325820 : Int)+1) * 38431835526649024665889 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G027082P00AtanRatio) = N3.frac (3440325820) 1099511627776 := root129_rdn_cert (3440325820 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G027082P00AtanDown = N3.frac (860081455) (274877906944) := by simp only [q11EdgeS005G027082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (3440325820 : Int) * 274877906944 = (860081455 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G027082P00AtanRatio) = q11EdgeS005G027082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G027082P00AtanUp_exact : rup q11EdgeS005G027082P00AtanRatio = q11EdgeS005G027082P00AtanUp := by
  have hBridge1 : q11EdgeS005G027082P00AtanRatio = N3.frac (120251603321098663556) (38431835526649024665889) := by simp only [q11EdgeS005G027082P00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (38431835526649024665889 : Nat) := by decide +kernel
  have hInt3 : ((3440325821 : Int)-1) * 38431835526649024665889 < (120251603321098663556 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (120251603321098663556 : Int) * 1099511627776 ≤ (3440325821 : Int) * 38431835526649024665889 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G027082P00AtanRatio) = N3.frac (3440325821) 1099511627776 := root129_rup_cert (3440325821 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G027082P00AtanUp = N3.frac (3440325821) (1099511627776) := by simp only [q11EdgeS005G027082P00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (3440325821 : Int) * 1099511627776 = (3440325821 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G027082P00AtanRatio) = q11EdgeS005G027082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G027082P00AtanH0 : Rat := ((1706593823995862641266925887993972645675129895272107313976401798110736315113760302867086212742513824334132569336916193 : Rat) / (693 * 2 ^ 380))
def q11EdgeS005G027082P00AtanH1 : Rat := ((7528840742459946890778720222655279191165723500348648882016304997159844203075807188040898448831 : Rat) / (693 * 2 ^ 304))
def q11EdgeS005G027082P00AtanH2 : Rat := ((298929798192403608603029926528118277540171988497165769910185938216132133 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS005G027082P00AtanH3 : Rat := ((565185782570992490246972594494417912086759591679 : Rat) / (693 * 2 ^ 152))
def q11EdgeS005G027082P00AtanH4 : Rat := ((831129843324074443357271 : Rat) / (99 * 2 ^ 76))
def q11EdgeS005G027082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G027082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G027082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G027082P00AtanP1 : Rat := ((739740109234917025 : Rat) / (1 * 2 ^ 76))
def q11EdgeS005G027082P00AtanP2 : Rat := ((547215429210886972414097458634850625 : Rat) / (1 * 2 ^ 152))
def q11EdgeS005G027082P00AtanP3 : Rat := ((404797201379493533624604112357944235578777795144390625 : Rat) / (1 * 2 ^ 228))
def q11EdgeS005G027082P00AtanP4 : Rat := ((299444725966455251204656328083343380720860759204956824447457816062890625 : Rat) / (1 * 2 ^ 304))
def q11EdgeS005G027082P00AtanP5 : Rat := ((221511274296245402045734770852537724279641015640484479648726132079908720755069603525390625 : Rat) / (1 * 2 ^ 380))
def q11EdgeS005G027082P00AtanP6 : Rat := ((163860774244670241561693600894059205392968467278806229250398034173691861789374969765795950133192402587890625 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS005G027082P00AtanH6_exact : hsum (-q11EdgeS005G027082P00AtanDown ^ 2) 6 0 = q11EdgeS005G027082P00AtanH6 := by
  have hBridge1 : q11EdgeS005G027082P00AtanDown = N3.frac (860081455) (274877906944) := by simp only [q11EdgeS005G027082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (860081455 : Int) * (860081455 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (739740109234917025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G027082P00AtanDown * q11EdgeS005G027082P00AtanDown) = N3.frac (739740109234917025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082P00AtanDown ^ 2) = (q11EdgeS005G027082P00AtanDown * q11EdgeS005G027082P00AtanDown) := pow_two q11EdgeS005G027082P00AtanDown
  have hBridge8 : (q11EdgeS005G027082P00AtanDown ^ 2) = N3.frac (739740109234917025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G027082P00AtanDown ^ 2)) = N3.frac (-739740109234917025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (739740109234917025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G027082P00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G027082P00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G027082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G027082P00AtanH5_exact : hsum (-q11EdgeS005G027082P00AtanDown ^ 2) 5 1 = q11EdgeS005G027082P00AtanH5 := by
  have hBridge1 : q11EdgeS005G027082P00AtanDown = N3.frac (860081455) (274877906944) := by simp only [q11EdgeS005G027082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (860081455 : Int) * (860081455 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (739740109234917025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G027082P00AtanDown * q11EdgeS005G027082P00AtanDown) = N3.frac (739740109234917025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082P00AtanDown ^ 2) = (q11EdgeS005G027082P00AtanDown * q11EdgeS005G027082P00AtanDown) := pow_two q11EdgeS005G027082P00AtanDown
  have hBridge8 : (q11EdgeS005G027082P00AtanDown ^ 2) = N3.frac (739740109234917025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G027082P00AtanDown ^ 2)) = N3.frac (-739740109234917025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (739740109234917025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G027082P00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G027082P00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G027082P00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G027082P00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-739740109234917025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G027082P00AtanDown ^ 2)) * q11EdgeS005G027082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G027082P00AtanDown ^ 2)) * q11EdgeS005G027082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G027082P00AtanDown ^ 2)) * q11EdgeS005G027082P00AtanH6)) = q11EdgeS005G027082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G027082P00AtanDown ^ 2) 5 0 q11EdgeS005G027082P00AtanH6 q11EdgeS005G027082P00AtanH5 q11EdgeS005G027082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_7d0c602b0e4904b2 : q11EdgeS005G027082P00AtanH4 = N3.frac (831129843324074443357271) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G027082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082P00AtanH4_exact : hsum (-q11EdgeS005G027082P00AtanDown ^ 2) 4 2 = q11EdgeS005G027082P00AtanH4 := by
  have hBridge1 : q11EdgeS005G027082P00AtanDown = N3.frac (860081455) (274877906944) := by simp only [q11EdgeS005G027082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (860081455 : Int) * (860081455 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (739740109234917025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G027082P00AtanDown * q11EdgeS005G027082P00AtanDown) = N3.frac (739740109234917025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082P00AtanDown ^ 2) = (q11EdgeS005G027082P00AtanDown * q11EdgeS005G027082P00AtanDown) := pow_two q11EdgeS005G027082P00AtanDown
  have hBridge8 : (q11EdgeS005G027082P00AtanDown ^ 2) = N3.frac (739740109234917025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G027082P00AtanDown ^ 2)) = N3.frac (-739740109234917025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (739740109234917025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G027082P00AtanH4 = N3.frac (831129843324074443357271) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_7d0c602b0e4904b2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G027082P00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G027082P00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-739740109234917025 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-739740109234917025 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G027082P00AtanDown ^ 2)) * q11EdgeS005G027082P00AtanH5) = N3.frac (-739740109234917025) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-739740109234917025 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (831129843324074443357271 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G027082P00AtanDown ^ 2)) * q11EdgeS005G027082P00AtanH5)) = N3.frac (831129843324074443357271) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (831129843324074443357271 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (831129843324074443357271 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G027082P00AtanDown ^ 2)) * q11EdgeS005G027082P00AtanH5)) = q11EdgeS005G027082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G027082P00AtanDown ^ 2) 4 1 q11EdgeS005G027082P00AtanH5 q11EdgeS005G027082P00AtanH4 q11EdgeS005G027082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_628a081ea8cd946c : q11EdgeS005G027082P00AtanH3 = N3.frac (565185782570992490246972594494417912086759591679) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G027082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082P00AtanH3_exact : hsum (-q11EdgeS005G027082P00AtanDown ^ 2) 3 3 = q11EdgeS005G027082P00AtanH3 := by
  have hBridge1 : q11EdgeS005G027082P00AtanDown = N3.frac (860081455) (274877906944) := by simp only [q11EdgeS005G027082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (860081455 : Int) * (860081455 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (739740109234917025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G027082P00AtanDown * q11EdgeS005G027082P00AtanDown) = N3.frac (739740109234917025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082P00AtanDown ^ 2) = (q11EdgeS005G027082P00AtanDown * q11EdgeS005G027082P00AtanDown) := pow_two q11EdgeS005G027082P00AtanDown
  have hBridge8 : (q11EdgeS005G027082P00AtanDown ^ 2) = N3.frac (739740109234917025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G027082P00AtanDown ^ 2)) = N3.frac (-739740109234917025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (739740109234917025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G027082P00AtanH3 = N3.frac (565185782570992490246972594494417912086759591679) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_628a081ea8cd946c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G027082P00AtanH4 = N3.frac (831129843324074443357271) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_7d0c602b0e4904b2
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-739740109234917025 : Int) * (831129843324074443357271 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-614820081088950301235629654594560115438775 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G027082P00AtanDown ^ 2)) * q11EdgeS005G027082P00AtanH4) = N3.frac (-614820081088950301235629654594560115438775) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-614820081088950301235629654594560115438775 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (565185782570992490246972594494417912086759591679 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G027082P00AtanDown ^ 2)) * q11EdgeS005G027082P00AtanH4)) = N3.frac (565185782570992490246972594494417912086759591679) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (565185782570992490246972594494417912086759591679 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (565185782570992490246972594494417912086759591679 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G027082P00AtanDown ^ 2)) * q11EdgeS005G027082P00AtanH4)) = q11EdgeS005G027082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G027082P00AtanDown ^ 2) 3 2 q11EdgeS005G027082P00AtanH4 q11EdgeS005G027082P00AtanH3 q11EdgeS005G027082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_47bcb53a273ad6d0 : q11EdgeS005G027082P00AtanH2 = N3.frac (298929798192403608603029926528118277540171988497165769910185938216132133) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G027082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082P00AtanH2_exact : hsum (-q11EdgeS005G027082P00AtanDown ^ 2) 2 4 = q11EdgeS005G027082P00AtanH2 := by
  have hBridge1 : q11EdgeS005G027082P00AtanDown = N3.frac (860081455) (274877906944) := by simp only [q11EdgeS005G027082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (860081455 : Int) * (860081455 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (739740109234917025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G027082P00AtanDown * q11EdgeS005G027082P00AtanDown) = N3.frac (739740109234917025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082P00AtanDown ^ 2) = (q11EdgeS005G027082P00AtanDown * q11EdgeS005G027082P00AtanDown) := pow_two q11EdgeS005G027082P00AtanDown
  have hBridge8 : (q11EdgeS005G027082P00AtanDown ^ 2) = N3.frac (739740109234917025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G027082P00AtanDown ^ 2)) = N3.frac (-739740109234917025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (739740109234917025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G027082P00AtanH2 = N3.frac (298929798192403608603029926528118277540171988497165769910185938216132133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_47bcb53a273ad6d0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G027082P00AtanH3 = N3.frac (565185782570992490246972594494417912086759591679) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_628a081ea8cd946c
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-739740109234917025 : Int) * (565185782570992490246972594494417912086759591679 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-418090592537088047587351351077473823333771992819552058178445434975 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G027082P00AtanDown ^ 2)) * q11EdgeS005G027082P00AtanH3) = N3.frac (-418090592537088047587351351077473823333771992819552058178445434975) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-418090592537088047587351351077473823333771992819552058178445434975 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298929798192403608603029926528118277540171988497165769910185938216132133 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G027082P00AtanDown ^ 2)) * q11EdgeS005G027082P00AtanH3)) = N3.frac (298929798192403608603029926528118277540171988497165769910185938216132133) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298929798192403608603029926528118277540171988497165769910185938216132133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298929798192403608603029926528118277540171988497165769910185938216132133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G027082P00AtanDown ^ 2)) * q11EdgeS005G027082P00AtanH3)) = q11EdgeS005G027082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G027082P00AtanDown ^ 2) 2 3 q11EdgeS005G027082P00AtanH3 q11EdgeS005G027082P00AtanH2 q11EdgeS005G027082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a1808f865cc13c37 : q11EdgeS005G027082P00AtanH1 = N3.frac (7528840742459946890778720222655279191165723500348648882016304997159844203075807188040898448831) (((693 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G027082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082P00AtanH1_exact : hsum (-q11EdgeS005G027082P00AtanDown ^ 2) 1 5 = q11EdgeS005G027082P00AtanH1 := by
  have hBridge1 : q11EdgeS005G027082P00AtanDown = N3.frac (860081455) (274877906944) := by simp only [q11EdgeS005G027082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (860081455 : Int) * (860081455 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (739740109234917025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G027082P00AtanDown * q11EdgeS005G027082P00AtanDown) = N3.frac (739740109234917025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082P00AtanDown ^ 2) = (q11EdgeS005G027082P00AtanDown * q11EdgeS005G027082P00AtanDown) := pow_two q11EdgeS005G027082P00AtanDown
  have hBridge8 : (q11EdgeS005G027082P00AtanDown ^ 2) = N3.frac (739740109234917025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G027082P00AtanDown ^ 2)) = N3.frac (-739740109234917025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (739740109234917025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G027082P00AtanH1 = N3.frac (7528840742459946890778720222655279191165723500348648882016304997159844203075807188040898448831) (((693 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_a1808f865cc13c37
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G027082P00AtanH2 = N3.frac (298929798192403608603029926528118277540171988497165769910185938216132133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_47bcb53a273ad6d0
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-739740109234917025 : Int) * (298929798192403608603029926528118277540171988497165769910185938216132133 : Int) * (((693 * 2 ^ 304 : Nat) : Int) : Int) = (-44226072313684069455041705782492080503682640651500334870103653949080849485278012938252865 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G027082P00AtanDown ^ 2)) * q11EdgeS005G027082P00AtanH2) = N3.frac (-44226072313684069455041705782492080503682640651500334870103653949080849485278012938252865) (((693 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 304 : Nat) : Int) + (-44226072313684069455041705782492080503682640651500334870103653949080849485278012938252865 : Int) * 3) * (((693 * 2 ^ 304 : Nat) : Int) : Int) = (7528840742459946890778720222655279191165723500348648882016304997159844203075807188040898448831 : Int) * 3 * ((693 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G027082P00AtanDown ^ 2)) * q11EdgeS005G027082P00AtanH2)) = N3.frac (7528840742459946890778720222655279191165723500348648882016304997159844203075807188040898448831) (((693 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (7528840742459946890778720222655279191165723500348648882016304997159844203075807188040898448831 : Int) * ((693 * 2 ^ 304 : Nat) : Int) = (7528840742459946890778720222655279191165723500348648882016304997159844203075807188040898448831 : Int) * ((693 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G027082P00AtanDown ^ 2)) * q11EdgeS005G027082P00AtanH2)) = q11EdgeS005G027082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G027082P00AtanDown ^ 2) 1 4 q11EdgeS005G027082P00AtanH2 q11EdgeS005G027082P00AtanH1 q11EdgeS005G027082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_2829d4d12e8a9fe4 : q11EdgeS005G027082P00AtanH0 = N3.frac (1706593823995862641266925887993972645675129895272107313976401798110736315113760302867086212742513824334132569336916193) (((693 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G027082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082P00AtanH0_exact : hsum (-q11EdgeS005G027082P00AtanDown ^ 2) 0 6 = q11EdgeS005G027082P00AtanH0 := by
  have hBridge1 : q11EdgeS005G027082P00AtanDown = N3.frac (860081455) (274877906944) := by simp only [q11EdgeS005G027082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (860081455 : Int) * (860081455 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (739740109234917025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G027082P00AtanDown * q11EdgeS005G027082P00AtanDown) = N3.frac (739740109234917025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082P00AtanDown ^ 2) = (q11EdgeS005G027082P00AtanDown * q11EdgeS005G027082P00AtanDown) := pow_two q11EdgeS005G027082P00AtanDown
  have hBridge8 : (q11EdgeS005G027082P00AtanDown ^ 2) = N3.frac (739740109234917025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G027082P00AtanDown ^ 2)) = N3.frac (-739740109234917025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (739740109234917025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G027082P00AtanH0 = N3.frac (1706593823995862641266925887993972645675129895272107313976401798110736315113760302867086212742513824334132569336916193) (((693 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_2829d4d12e8a9fe4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G027082P00AtanH1 = N3.frac (7528840742459946890778720222655279191165723500348648882016304997159844203075807188040898448831) (((693 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_a1808f865cc13c37
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-739740109234917025 : Int) * (7528840742459946890778720222655279191165723500348648882016304997159844203075807188040898448831 : Int) * (((693 * 2 ^ 380 : Nat) : Int) : Int) = (-5569385473239614910036343497627257386311879927344829108659960656509114212631739794194422189084358304505493247775 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G027082P00AtanDown ^ 2)) * q11EdgeS005G027082P00AtanH1) = N3.frac (-5569385473239614910036343497627257386311879927344829108659960656509114212631739794194422189084358304505493247775) (((693 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 380 : Nat) : Int) + (-5569385473239614910036343497627257386311879927344829108659960656509114212631739794194422189084358304505493247775 : Int) * 1) * (((693 * 2 ^ 380 : Nat) : Int) : Int) = (1706593823995862641266925887993972645675129895272107313976401798110736315113760302867086212742513824334132569336916193 : Int) * 1 * ((693 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G027082P00AtanDown ^ 2)) * q11EdgeS005G027082P00AtanH1)) = N3.frac (1706593823995862641266925887993972645675129895272107313976401798110736315113760302867086212742513824334132569336916193) (((693 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1706593823995862641266925887993972645675129895272107313976401798110736315113760302867086212742513824334132569336916193 : Int) * ((693 * 2 ^ 380 : Nat) : Int) = (1706593823995862641266925887993972645675129895272107313976401798110736315113760302867086212742513824334132569336916193 : Int) * ((693 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G027082P00AtanDown ^ 2)) * q11EdgeS005G027082P00AtanH1)) = q11EdgeS005G027082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G027082P00AtanDown ^ 2) 0 5 q11EdgeS005G027082P00AtanH1 q11EdgeS005G027082P00AtanH0 q11EdgeS005G027082P00AtanH1_exact hBridge33
theorem q11EdgeS005G027082P00AtanP0_exact : (q11EdgeS005G027082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G027082P00AtanP0 := by
  have hBridge1 : q11EdgeS005G027082P00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G027082P00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G027082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_622f852fd5d45341 : q11EdgeS005G027082P00AtanP1 = N3.frac (739740109234917025) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G027082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082P00AtanP1_exact : (q11EdgeS005G027082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G027082P00AtanP1 := by
  have hBridge1 : q11EdgeS005G027082P00AtanP1 = N3.frac (739740109234917025) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_622f852fd5d45341
  have hBridge2 : q11EdgeS005G027082P00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G027082P00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G027082P00AtanDown = N3.frac (860081455) (274877906944) := by simp only [q11EdgeS005G027082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (860081455 : Int) * (860081455 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (739740109234917025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G027082P00AtanDown * q11EdgeS005G027082P00AtanDown) = N3.frac (739740109234917025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082P00AtanDown ^ 2) = (q11EdgeS005G027082P00AtanDown * q11EdgeS005G027082P00AtanDown) := pow_two q11EdgeS005G027082P00AtanDown
  have hBridge10 : (q11EdgeS005G027082P00AtanDown ^ 2) = N3.frac (739740109234917025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (739740109234917025 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (739740109234917025 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G027082P00AtanP0 * (q11EdgeS005G027082P00AtanDown ^ 2)) = N3.frac (739740109234917025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (739740109234917025 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (739740109234917025 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G027082P00AtanP0 * (q11EdgeS005G027082P00AtanDown ^ 2)) = q11EdgeS005G027082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082P00AtanDown ^ 2) 0 q11EdgeS005G027082P00AtanP0 q11EdgeS005G027082P00AtanP1 q11EdgeS005G027082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d4faa5fe21234ed4 : q11EdgeS005G027082P00AtanP2 = N3.frac (547215429210886972414097458634850625) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G027082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082P00AtanP2_exact : (q11EdgeS005G027082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G027082P00AtanP2 := by
  have hBridge1 : q11EdgeS005G027082P00AtanP2 = N3.frac (547215429210886972414097458634850625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_d4faa5fe21234ed4
  have hBridge2 : q11EdgeS005G027082P00AtanP1 = N3.frac (739740109234917025) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_622f852fd5d45341
  have hBridge3 : q11EdgeS005G027082P00AtanDown = N3.frac (860081455) (274877906944) := by simp only [q11EdgeS005G027082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (860081455 : Int) * (860081455 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (739740109234917025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G027082P00AtanDown * q11EdgeS005G027082P00AtanDown) = N3.frac (739740109234917025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082P00AtanDown ^ 2) = (q11EdgeS005G027082P00AtanDown * q11EdgeS005G027082P00AtanDown) := pow_two q11EdgeS005G027082P00AtanDown
  have hBridge10 : (q11EdgeS005G027082P00AtanDown ^ 2) = N3.frac (739740109234917025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (739740109234917025 : Int) * (739740109234917025 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (547215429210886972414097458634850625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G027082P00AtanP1 * (q11EdgeS005G027082P00AtanDown ^ 2)) = N3.frac (547215429210886972414097458634850625) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (547215429210886972414097458634850625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (547215429210886972414097458634850625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G027082P00AtanP1 * (q11EdgeS005G027082P00AtanDown ^ 2)) = q11EdgeS005G027082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082P00AtanDown ^ 2) 1 q11EdgeS005G027082P00AtanP1 q11EdgeS005G027082P00AtanP2 q11EdgeS005G027082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_4652a66a59241df8 : q11EdgeS005G027082P00AtanP3 = N3.frac (404797201379493533624604112357944235578777795144390625) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G027082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082P00AtanP3_exact : (q11EdgeS005G027082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G027082P00AtanP3 := by
  have hBridge1 : q11EdgeS005G027082P00AtanP3 = N3.frac (404797201379493533624604112357944235578777795144390625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_4652a66a59241df8
  have hBridge2 : q11EdgeS005G027082P00AtanP2 = N3.frac (547215429210886972414097458634850625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_d4faa5fe21234ed4
  have hBridge3 : q11EdgeS005G027082P00AtanDown = N3.frac (860081455) (274877906944) := by simp only [q11EdgeS005G027082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (860081455 : Int) * (860081455 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (739740109234917025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G027082P00AtanDown * q11EdgeS005G027082P00AtanDown) = N3.frac (739740109234917025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082P00AtanDown ^ 2) = (q11EdgeS005G027082P00AtanDown * q11EdgeS005G027082P00AtanDown) := pow_two q11EdgeS005G027082P00AtanDown
  have hBridge10 : (q11EdgeS005G027082P00AtanDown ^ 2) = N3.frac (739740109234917025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (547215429210886972414097458634850625 : Int) * (739740109234917025 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (404797201379493533624604112357944235578777795144390625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G027082P00AtanP2 * (q11EdgeS005G027082P00AtanDown ^ 2)) = N3.frac (404797201379493533624604112357944235578777795144390625) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (404797201379493533624604112357944235578777795144390625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (404797201379493533624604112357944235578777795144390625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G027082P00AtanP2 * (q11EdgeS005G027082P00AtanDown ^ 2)) = q11EdgeS005G027082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082P00AtanDown ^ 2) 2 q11EdgeS005G027082P00AtanP2 q11EdgeS005G027082P00AtanP3 q11EdgeS005G027082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_2d0b1b4932102f2a : q11EdgeS005G027082P00AtanP4 = N3.frac (299444725966455251204656328083343380720860759204956824447457816062890625) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G027082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082P00AtanP4_exact : (q11EdgeS005G027082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G027082P00AtanP4 := by
  have hBridge1 : q11EdgeS005G027082P00AtanP4 = N3.frac (299444725966455251204656328083343380720860759204956824447457816062890625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_2d0b1b4932102f2a
  have hBridge2 : q11EdgeS005G027082P00AtanP3 = N3.frac (404797201379493533624604112357944235578777795144390625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_4652a66a59241df8
  have hBridge3 : q11EdgeS005G027082P00AtanDown = N3.frac (860081455) (274877906944) := by simp only [q11EdgeS005G027082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (860081455 : Int) * (860081455 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (739740109234917025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G027082P00AtanDown * q11EdgeS005G027082P00AtanDown) = N3.frac (739740109234917025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082P00AtanDown ^ 2) = (q11EdgeS005G027082P00AtanDown * q11EdgeS005G027082P00AtanDown) := pow_two q11EdgeS005G027082P00AtanDown
  have hBridge10 : (q11EdgeS005G027082P00AtanDown ^ 2) = N3.frac (739740109234917025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (404797201379493533624604112357944235578777795144390625 : Int) * (739740109234917025 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (299444725966455251204656328083343380720860759204956824447457816062890625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G027082P00AtanP3 * (q11EdgeS005G027082P00AtanDown ^ 2)) = N3.frac (299444725966455251204656328083343380720860759204956824447457816062890625) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (299444725966455251204656328083343380720860759204956824447457816062890625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (299444725966455251204656328083343380720860759204956824447457816062890625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G027082P00AtanP3 * (q11EdgeS005G027082P00AtanDown ^ 2)) = q11EdgeS005G027082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082P00AtanDown ^ 2) 3 q11EdgeS005G027082P00AtanP3 q11EdgeS005G027082P00AtanP4 q11EdgeS005G027082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_7ee8f2c5c94fa18e : q11EdgeS005G027082P00AtanP5 = N3.frac (221511274296245402045734770852537724279641015640484479648726132079908720755069603525390625) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G027082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082P00AtanP5_exact : (q11EdgeS005G027082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G027082P00AtanP5 := by
  have hBridge1 : q11EdgeS005G027082P00AtanP5 = N3.frac (221511274296245402045734770852537724279641015640484479648726132079908720755069603525390625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_7ee8f2c5c94fa18e
  have hBridge2 : q11EdgeS005G027082P00AtanP4 = N3.frac (299444725966455251204656328083343380720860759204956824447457816062890625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_2d0b1b4932102f2a
  have hBridge3 : q11EdgeS005G027082P00AtanDown = N3.frac (860081455) (274877906944) := by simp only [q11EdgeS005G027082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (860081455 : Int) * (860081455 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (739740109234917025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G027082P00AtanDown * q11EdgeS005G027082P00AtanDown) = N3.frac (739740109234917025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082P00AtanDown ^ 2) = (q11EdgeS005G027082P00AtanDown * q11EdgeS005G027082P00AtanDown) := pow_two q11EdgeS005G027082P00AtanDown
  have hBridge10 : (q11EdgeS005G027082P00AtanDown ^ 2) = N3.frac (739740109234917025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (299444725966455251204656328083343380720860759204956824447457816062890625 : Int) * (739740109234917025 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (221511274296245402045734770852537724279641015640484479648726132079908720755069603525390625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G027082P00AtanP4 * (q11EdgeS005G027082P00AtanDown ^ 2)) = N3.frac (221511274296245402045734770852537724279641015640484479648726132079908720755069603525390625) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (221511274296245402045734770852537724279641015640484479648726132079908720755069603525390625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (221511274296245402045734770852537724279641015640484479648726132079908720755069603525390625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G027082P00AtanP4 * (q11EdgeS005G027082P00AtanDown ^ 2)) = q11EdgeS005G027082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082P00AtanDown ^ 2) 4 q11EdgeS005G027082P00AtanP4 q11EdgeS005G027082P00AtanP5 q11EdgeS005G027082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d6a76fb1ed6cfcab : q11EdgeS005G027082P00AtanP6 = N3.frac (163860774244670241561693600894059205392968467278806229250398034173691861789374969765795950133192402587890625) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS005G027082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082P00AtanP6_exact : (q11EdgeS005G027082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G027082P00AtanP6 := by
  have hBridge1 : q11EdgeS005G027082P00AtanP6 = N3.frac (163860774244670241561693600894059205392968467278806229250398034173691861789374969765795950133192402587890625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_d6a76fb1ed6cfcab
  have hBridge2 : q11EdgeS005G027082P00AtanP5 = N3.frac (221511274296245402045734770852537724279641015640484479648726132079908720755069603525390625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_7ee8f2c5c94fa18e
  have hBridge3 : q11EdgeS005G027082P00AtanDown = N3.frac (860081455) (274877906944) := by simp only [q11EdgeS005G027082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (860081455 : Int) * (860081455 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (739740109234917025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G027082P00AtanDown * q11EdgeS005G027082P00AtanDown) = N3.frac (739740109234917025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082P00AtanDown ^ 2) = (q11EdgeS005G027082P00AtanDown * q11EdgeS005G027082P00AtanDown) := pow_two q11EdgeS005G027082P00AtanDown
  have hBridge10 : (q11EdgeS005G027082P00AtanDown ^ 2) = N3.frac (739740109234917025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (221511274296245402045734770852537724279641015640484479648726132079908720755069603525390625 : Int) * (739740109234917025 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (163860774244670241561693600894059205392968467278806229250398034173691861789374969765795950133192402587890625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G027082P00AtanP5 * (q11EdgeS005G027082P00AtanDown ^ 2)) = N3.frac (163860774244670241561693600894059205392968467278806229250398034173691861789374969765795950133192402587890625) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (163860774244670241561693600894059205392968467278806229250398034173691861789374969765795950133192402587890625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (163860774244670241561693600894059205392968467278806229250398034173691861789374969765795950133192402587890625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G027082P00AtanP5 * (q11EdgeS005G027082P00AtanDown ^ 2)) = q11EdgeS005G027082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082P00AtanDown ^ 2) 5 q11EdgeS005G027082P00AtanP5 q11EdgeS005G027082P00AtanP6 q11EdgeS005G027082P00AtanP5_exact hBridge19
def q11EdgeS005G027082P00AtanSeries : QI := ⟨((1441759347996205497160943277191353589658198282703043473316325588478734363456155524190704568644324381080623877553536711579533574400263822011479108199045 : Rat) / (9009 * 2 ^ 494)), ((1441759348415283261460407115716915847502830263657726204401643002718326368577155100289486099502224202923187136965464854288160899910131524365604603190651 : Rat) / (9009 * 2 ^ 494))⟩
def q11EdgeS005G027082P00AtanShifted : QI := ⟨((54513569854920782910091810440745881518295594684446214073329400629778665609305732948111334357700112667525398497243917797193907615880220709410613839410122191444088090441 : Rat) / (4295825958251953125 * 2 ^ 494)), ((54513569855120614760725920695083584721824372184975349660500864081290360321532227474532450327704648988746771050397935888134150808696313605202353871009424386546324312247 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS005G027082P00AtanPositive : QI := ⟨((54513569854920782910091810440745881518295594684446214073329400629778665609305732948111334357700112667525398497243917797193907615880220709410613839410122191444088090441 : Rat) / (4295825958251953125 * 2 ^ 494)), ((54513569855120614760725920695083584721824372184975349660500864081290360321532227474532450327704648988746771050397935888134150808696313605202353871009424386546324312247 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS005G027082P00AtanValue : QI := ⟨((-272797203259 : Rat) / 1099511627776), ((-272797203257 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_84f097d22a5e0307 : q11EdgeS005G027082P00AtanSeries.lo = N3.frac (1441759347996205497160943277191353589658198282703043473316325588478734363456155524190704568644324381080623877553536711579533574400263822011479108199045) (((9009 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G027082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cc337b482ed13594 : q11EdgeS005G027082P00AtanSeries.hi = N3.frac (1441759348415283261460407115716915847502830263657726204401643002718326368577155100289486099502224202923187136965464854288160899910131524365604603190651) (((9009 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G027082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082P00AtanSeries_exact : atser q11EdgeS005G027082P00AtanRatio = q11EdgeS005G027082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G027082P00AtanRatio q11EdgeS005G027082P00AtanDown q11EdgeS005G027082P00AtanUp q11EdgeS005G027082P00AtanH0 q11EdgeS005G027082P00AtanP6 q11EdgeS005G027082P00AtanSeries
    q11EdgeS005G027082P00AtanDown_exact q11EdgeS005G027082P00AtanUp_exact q11EdgeS005G027082P00AtanH0_exact q11EdgeS005G027082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G027082P00AtanDown = N3.frac (860081455) (274877906944) := by simp only [q11EdgeS005G027082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G027082P00AtanUp = N3.frac (3440325821) (1099511627776) := by simp only [q11EdgeS005G027082P00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G027082P00AtanH0 = N3.frac (1706593823995862641266925887993972645675129895272107313976401798110736315113760302867086212742513824334132569336916193) (((693 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_2829d4d12e8a9fe4
  have hBridge7 : q11EdgeS005G027082P00AtanP6 = N3.frac (163860774244670241561693600894059205392968467278806229250398034173691861789374969765795950133192402587890625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_d6a76fb1ed6cfcab
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 274877906944 ≤ (860081455 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G027082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (860081455 : Int) * (1706593823995862641266925887993972645675129895272107313976401798110736315113760302867086212742513824334132569336916193 : Int) * (((693 * 2 ^ 418 : Nat) : Int) : Int) = (1467809699236375454481000661123023024322465177639631679520965494183698341024381451811164181466020830390915146398183264488500815 : Int) * 274877906944 * ((693 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G027082P00AtanDown * q11EdgeS005G027082P00AtanH0) = N3.frac (1467809699236375454481000661123023024322465177639631679520965494183698341024381451811164181466020830390915146398183264488500815) (((693 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (860081455 : Int) * (163860774244670241561693600894059205392968467278806229250398034173691861789374969765795950133192402587890625 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (140933613129782507357582904521151742230528166106275552316745900561248619209464527536746790023663565412738734130859375 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G027082P00AtanDown * q11EdgeS005G027082P00AtanP6) = N3.frac (140933613129782507357582904521151742230528166106275552316745900561248619209464527536746790023663565412738734130859375) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (140933613129782507357582904521151742230528166106275552316745900561248619209464527536746790023663565412738734130859375 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (140933613129782507357582904521151742230528166106275552316745900561248619209464527536746790023663565412738734130859375 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G027082P00AtanDown * q11EdgeS005G027082P00AtanP6) / (13 : Rat)) = N3.frac (140933613129782507357582904521151742230528166106275552316745900561248619209464527536746790023663565412738734130859375) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((1467809699236375454481000661123023024322465177639631679520965494183698341024381451811164181466020830390915146398183264488500815 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (140933613129782507357582904521151742230528166106275552316745900561248619209464527536746790023663565412738734130859375 : Int) * ((693 * 2 ^ 418 : Nat) : Int)) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (1441759347996205497160943277191353589658198282703043473316325588478734363456155524190704568644324381080623877553536711579533574400263822011479108199045 : Int) * ((693 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G027082P00AtanDown * q11EdgeS005G027082P00AtanH0) - ((q11EdgeS005G027082P00AtanDown * q11EdgeS005G027082P00AtanP6) / (13 : Rat))) = N3.frac (1441759347996205497160943277191353589658198282703043473316325588478734363456155524190704568644324381080623877553536711579533574400263822011479108199045) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((1467809699236375454481000661123023024322465177639631679520965494183698341024381451811164181466020830390915146398183264488500815 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (140933613129782507357582904521151742230528166106275552316745900561248619209464527536746790023663565412738734130859375 : Int) * ((693 * 2 ^ 418 : Nat) : Int)) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (1441759347996205497160943277191548923645996161258241083221991904793465875494378822106215578462502271666848195388702642630506372101925877896984479292795 : Int) * ((693 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G027082P00AtanDown * q11EdgeS005G027082P00AtanH0) + ((q11EdgeS005G027082P00AtanDown * q11EdgeS005G027082P00AtanP6) / (13 : Rat))) = N3.frac (1441759347996205497160943277191548923645996161258241083221991904793465875494378822106215578462502271666848195388702642630506372101925877896984479292795) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((3440325821 : Int) * 274877906944 - (860081455 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge43 : (q11EdgeS005G027082P00AtanUp - q11EdgeS005G027082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((1441759347996205497160943277191548923645996161258241083221991904793465875494378822106215578462502271666848195388702642630506372101925877896984479292795 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 494 : Nat) : Int)) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (1441759348415283261460407115716915847502830263657726204401643002718326368577155100289486099502224202923187136965464854288160899910131524365604603190651 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G027082P00AtanDown * q11EdgeS005G027082P00AtanH0) + ((q11EdgeS005G027082P00AtanDown * q11EdgeS005G027082P00AtanP6) / (13 : Rat))) + (q11EdgeS005G027082P00AtanUp - q11EdgeS005G027082P00AtanDown)) = N3.frac (1441759348415283261460407115716915847502830263657726204401643002718326368577155100289486099502224202923187136965464854288160899910131524365604603190651) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G027082P00AtanSeries.lo = N3.frac (1441759347996205497160943277191353589658198282703043473316325588478734363456155524190704568644324381080623877553536711579533574400263822011479108199045) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_84f097d22a5e0307
  have hBridge52 : q11EdgeS005G027082P00AtanSeries.hi = N3.frac (1441759348415283261460407115716915847502830263657726204401643002718326368577155100289486099502224202923187136965464854288160899910131524365604603190651) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_cc337b482ed13594
  have hInt53 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (1441759347996205497160943277191353589658198282703043473316325588478734363456155524190704568644324381080623877553536711579533574400263822011479108199045 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) = (1441759347996205497160943277191353589658198282703043473316325588478734363456155524190704568644324381080623877553536711579533574400263822011479108199045 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G027082P00AtanDown * q11EdgeS005G027082P00AtanH0) - ((q11EdgeS005G027082P00AtanDown * q11EdgeS005G027082P00AtanP6) / (13 : Rat))) = q11EdgeS005G027082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (1441759348415283261460407115716915847502830263657726204401643002718326368577155100289486099502224202923187136965464854288160899910131524365604603190651 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) = (1441759348415283261460407115716915847502830263657726204401643002718326368577155100289486099502224202923187136965464854288160899910131524365604603190651 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G027082P00AtanDown * q11EdgeS005G027082P00AtanH0) + ((q11EdgeS005G027082P00AtanDown * q11EdgeS005G027082P00AtanP6) / (13 : Rat))) + (q11EdgeS005G027082P00AtanUp - q11EdgeS005G027082P00AtanDown)) = q11EdgeS005G027082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_6ef7dbad1fc461fd : q11EdgeS005G027082P00AtanShifted.lo = N3.frac (54513569854920782910091810440745881518295594684446214073329400629778665609305732948111334357700112667525398497243917797193907615880220709410613839410122191444088090441) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G027082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_552432a120e4bba2 : q11EdgeS005G027082P00AtanShifted.hi = N3.frac (54513569855120614760725920695083584721824372184975349660500864081290360321532227474532450327704648988746771050397935888134150808696313605202353871009424386546324312247) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G027082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082P00AtanShifted_exact : atanS q11EdgeS005G027082P00AtanReduced = q11EdgeS005G027082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G027082P00AtanReduced q11EdgeS005G027082P00AtanRatio q11EdgeS005G027082P00AtanIndex q11EdgeS005G027082P00AtanSeries q11EdgeS005G027082P00AtanShifted
    q11EdgeS005G027082P00AtanIndex_exact q11EdgeS005G027082P00AtanRatio_exact q11EdgeS005G027082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G027082P00AtanSeries.lo = N3.frac (1441759347996205497160943277191353589658198282703043473316325588478734363456155524190704568644324381080623877553536711579533574400263822011479108199045) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_84f097d22a5e0307
  have hBridge9 : q11EdgeS005G027082P00AtanSeries.hi = N3.frac (1441759348415283261460407115716915847502830263657726204401643002718326368577155100289486099502224202923187136965464854288160899910131524365604603190651) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_cc337b482ed13594
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) + (1441759347996205497160943277191353589658198282703043473316325588478734363456155524190704568644324381080623877553536711579533574400263822011479108199045 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (54513569854920782910091810440745881518295594684446214073329400629778665609305732948111334357700112667525398497243917797193907615880220709410613839410122191444088090441 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G027082P00AtanSeries.lo) = N3.frac (54513569854920782910091810440745881518295594684446214073329400629778665609305732948111334357700112667525398497243917797193907615880220709410613839410122191444088090441) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) + (1441759348415283261460407115716915847502830263657726204401643002718326368577155100289486099502224202923187136965464854288160899910131524365604603190651 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (54513569855120614760725920695083584721824372184975349660500864081290360321532227474532450327704648988746771050397935888134150808696313605202353871009424386546324312247 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G027082P00AtanSeries.hi) = N3.frac (54513569855120614760725920695083584721824372184975349660500864081290360321532227474532450327704648988746771050397935888134150808696313605202353871009424386546324312247) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G027082P00AtanShifted.lo = N3.frac (54513569854920782910091810440745881518295594684446214073329400629778665609305732948111334357700112667525398497243917797193907615880220709410613839410122191444088090441) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6ef7dbad1fc461fd
  have hBridge21 : q11EdgeS005G027082P00AtanShifted.hi = N3.frac (54513569855120614760725920695083584721824372184975349660500864081290360321532227474532450327704648988746771050397935888134150808696313605202353871009424386546324312247) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_552432a120e4bba2
  have hInt22 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (54513569854920782910091810440745881518295594684446214073329400629778665609305732948111334357700112667525398497243917797193907615880220709410613839410122191444088090441 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (54513569854920782910091810440745881518295594684446214073329400629778665609305732948111334357700112667525398497243917797193907615880220709410613839410122191444088090441 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G027082P00AtanSeries.lo) = q11EdgeS005G027082P00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (54513569855120614760725920695083584721824372184975349660500864081290360321532227474532450327704648988746771050397935888134150808696313605202353871009424386546324312247 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (54513569855120614760725920695083584721824372184975349660500864081290360321532227474532450327704648988746771050397935888134150808696313605202353871009424386546324312247 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G027082P00AtanSeries.hi) = q11EdgeS005G027082P00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G027082P00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_d38dda5ca40641c7 : q11EdgeS005G027082P00AtanPositive.lo = N3.frac (54513569854920782910091810440745881518295594684446214073329400629778665609305732948111334357700112667525398497243917797193907615880220709410613839410122191444088090441) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G027082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9ffa4b0564877bec : q11EdgeS005G027082P00AtanPositive.hi = N3.frac (54513569855120614760725920695083584721824372184975349660500864081290360321532227474532450327704648988746771050397935888134150808696313605202353871009424386546324312247) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G027082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082P00AtanPositive_exact : atanP q11EdgeS005G027082P00AtanMagnitude = q11EdgeS005G027082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G027082P00AtanMagnitude q11EdgeS005G027082P00AtanReduced q11EdgeS005G027082P00AtanShifted q11EdgeS005G027082P00AtanPositive
    q11EdgeS005G027082P00AtanReduced_exact q11EdgeS005G027082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G027082P00AtanMagnitude = N3.frac (2288990702349024665889) (9035711206075000000000) := by simp only [q11EdgeS005G027082P00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (9035711206075000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (2288990702349024665889 : Int) * 1 ≤ (1 : Int) * 9035711206075000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G027082P00AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G027082P00AtanShifted.lo = N3.frac (54513569854920782910091810440745881518295594684446214073329400629778665609305732948111334357700112667525398497243917797193907615880220709410613839410122191444088090441) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6ef7dbad1fc461fd
  have hBridge10 : q11EdgeS005G027082P00AtanShifted.hi = N3.frac (54513569855120614760725920695083584721824372184975349660500864081290360321532227474532450327704648988746771050397935888134150808696313605202353871009424386546324312247) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_552432a120e4bba2
  have hBridge11 : q11EdgeS005G027082P00AtanPositive.lo = N3.frac (54513569854920782910091810440745881518295594684446214073329400629778665609305732948111334357700112667525398497243917797193907615880220709410613839410122191444088090441) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d38dda5ca40641c7
  have hBridge12 : q11EdgeS005G027082P00AtanPositive.hi = N3.frac (54513569855120614760725920695083584721824372184975349660500864081290360321532227474532450327704648988746771050397935888134150808696313605202353871009424386546324312247) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9ffa4b0564877bec
  have hInt13 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (54513569854920782910091810440745881518295594684446214073329400629778665609305732948111334357700112667525398497243917797193907615880220709410613839410122191444088090441 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (54513569854920782910091810440745881518295594684446214073329400629778665609305732948111334357700112667525398497243917797193907615880220709410613839410122191444088090441 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G027082P00AtanShifted.lo = q11EdgeS005G027082P00AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt19 : (54513569855120614760725920695083584721824372184975349660500864081290360321532227474532450327704648988746771050397935888134150808696313605202353871009424386546324312247 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (54513569855120614760725920695083584721824372184975349660500864081290360321532227474532450327704648988746771050397935888134150808696313605202353871009424386546324312247 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G027082P00AtanShifted.hi = q11EdgeS005G027082P00AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G027082P00AtanValue_exact : atanI q11EdgeS005G027082P00AtanArgument = q11EdgeS005G027082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G027082P00AtanArgument q11EdgeS005G027082P00AtanMagnitude q11EdgeS005G027082P00AtanPositive q11EdgeS005G027082P00AtanValue
    q11EdgeS005G027082P00AtanMagnitude_exact q11EdgeS005G027082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G027082P00AtanArgument = N3.frac (-2288990702349024665889) (9035711206075000000000) := by simp only [q11EdgeS005G027082P00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (9035711206075000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-2288990702349024665889 : Int) * 1 < (0 : Int) * 9035711206075000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G027082P00AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G027082P00AtanPositive.lo = N3.frac (54513569854920782910091810440745881518295594684446214073329400629778665609305732948111334357700112667525398497243917797193907615880220709410613839410122191444088090441) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d38dda5ca40641c7
  have hBridge10 : q11EdgeS005G027082P00AtanPositive.hi = N3.frac (54513569855120614760725920695083584721824372184975349660500864081290360321532227474532450327704648988746771050397935888134150808696313605202353871009424386546324312247) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9ffa4b0564877bec
  have hBridge11 : (-q11EdgeS005G027082P00AtanPositive.hi) = N3.frac (-54513569855120614760725920695083584721824372184975349660500864081290360321532227474532450327704648988746771050397935888134150808696313605202353871009424386546324312247) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (54513569855120614760725920695083584721824372184975349660500864081290360321532227474532450327704648988746771050397935888134150808696313605202353871009424386546324312247) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)))
  have hInt12 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : (-272797203259 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) ≤ (-54513569855120614760725920695083584721824372184975349660500864081290360321532227474532450327704648988746771050397935888134150808696313605202353871009424386546324312247 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 64080060737907336094636563219997756188840125578332304003480757240186362284045722781776316446622929544507294757385861077437269642502346384368011263660720611697337827328 rfl
  have hInt14 : (-54513569855120614760725920695083584721824372184975349660500864081290360321532227474532450327704648988746771050397935888134150808696313605202353871009424386546324312247 : Int) * 1099511627776 < ((-272797203259 : Int)+1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 155637382151129960878151010555054081689981129634704610825348500957196247052104812153097415447900501456890211668182515998071252333237561133791115264339279388302662172671 rfl
  have hBridge15 : (rdn (-q11EdgeS005G027082P00AtanPositive.hi)) = N3.frac (-272797203259) 1099511627776 := root129_rdn_cert (-272797203259 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G027082P00AtanPositive.lo) = N3.frac (-54513569854920782910091810440745881518295594684446214073329400629778665609305732948111334357700112667525398497243917797193907615880220709410613839410122191444088090441) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (54513569854920782910091810440745881518295594684446214073329400629778665609305732948111334357700112667525398497243917797193907615880220709410613839410122191444088090441) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)))
  have hInt17 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((-272797203257 : Int)-1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) < (-54513569854920782910091810440745881518295594684446214073329400629778665609305732948111334357700112667525398497243917797193907615880220709410613839410122191444088090441 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 64080061221071102658150403566041895176133441130400712362366199983328638887530647685059505202325646902413302336476275280454476927168061305379317858250403587280584310783 rfl
  have hInt19 : (-54513569854920782910091810440745881518295594684446214073329400629778665609305732948111334357700112667525398497243917797193907615880220709410613839410122191444088090441 : Int) * 1099511627776 ≤ (-272797203257 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 155637381667966194314637170209009942702687814082636202466463058214053970448619887249814226692197784098984204089092101795054045048571846212779808669749596412719415689216 rfl
  have hBridge20 : (rup (-q11EdgeS005G027082P00AtanPositive.lo)) = N3.frac (-272797203257) 1099511627776 := root129_rup_cert (-272797203257 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G027082P00AtanValue.lo = N3.frac (-272797203259) (1099511627776) := by simp only [q11EdgeS005G027082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G027082P00AtanValue.hi = N3.frac (-272797203257) (1099511627776) := by simp only [q11EdgeS005G027082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-272797203259 : Int) * 1099511627776 = (-272797203259 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G027082P00AtanPositive.hi)) = q11EdgeS005G027082P00AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-272797203257 : Int) * 1099511627776 = (-272797203257 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G027082P00AtanPositive.lo)) = q11EdgeS005G027082P00AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G027082P00 : EV := ⟨⟨((74572133111 : Rat) / 1099511627776), ((74572133113 : Rat) / 1099511627776)⟩, ⟨((-847671317497 : Rat) / 2199023255552), ((-847671317495 : Rat) / 2199023255552)⟩, ⟨((-272797203259 : Rat) / 1099511627776), ((-272797203257 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G027082P00AtU_exact : edge q11EdgeS005G027082P00U q11EdgeS005G027082Y = q11EdgeS005G027082P00 := by
  refine q11Edge082_exact q11EdgeS005G027082P00U q11EdgeS005G027082Y q11EdgeS005G027082P00LogArgument q11EdgeS005G027082P00AtanArgument q11EdgeS005G027082P00LogValue q11EdgeS005G027082P00AtanValue q11EdgeS005G027082P00
    q11EdgeS005G027082P00LogArgument_exact q11EdgeS005G027082P00AtanArgument_exact q11EdgeS005G027082P00LogValue_exact q11EdgeS005G027082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G027082P00U = N3.frac (-2288990702349024665889) (13704999256244439445000) := by simp only [q11EdgeS005G027082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (13704999256244439445000 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-2288990702349024665889 : Int) * 1 < (0 : Int) * 13704999256244439445000 := by decide +kernel
  have hBridge19 : q11EdgeS005G027082P00U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (2740999851248887889 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 2740999851248887889 ≤ (1807142241215000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G027082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G027082P00LogValue.lo = N3.frac (-847671317497) (1099511627776) := by simp only [q11EdgeS005G027082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G027082P00LogValue.hi = N3.frac (-847671317495) (1099511627776) := by simp only [q11EdgeS005G027082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-847671317497 : Int) * (2199023255552 : Int) = (-847671317497 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082P00LogValue.lo) = N3.frac (-847671317497) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-847671317495 : Int) * (2199023255552 : Int) = (-847671317495 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082P00LogValue.hi) = N3.frac (-847671317495) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G027082P00AtanValue.lo = N3.frac (-272797203259) (1099511627776) := by simp only [q11EdgeS005G027082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G027082P00AtanValue.hi = N3.frac (-272797203257) (1099511627776) := by simp only [q11EdgeS005G027082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-847671317495 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-3046694573047 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082P00LogValue.hi) - (1 : Rat)) = N3.frac (-3046694573047) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (13704999256244439445000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (30137612081804385893441224048640000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-2288990702349024665889 : Int) * (-3046694573047 : Int) * (30137612081804385893441224048640000 : Int) = (6973855550601814364417558679693783 : Int) * 13704999256244439445000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G027082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082P00LogValue.hi) - (1 : Rat))) = N3.frac (6973855550601814364417558679693783) (30137612081804385893441224048640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (47090018877819352958501912576 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (1807142241215000000 : Int) * (-272797203259 : Int) * (47090018877819352958501912576 : Int) = (-7702864832728955658120078125 : Int) * 2740999851248887889 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G027082Y * q11EdgeS005G027082P00AtanValue.lo) = N3.frac (-7702864832728955658120078125) (47090018877819352958501912576) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (30137612081804385893441224048640000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (47090018877819352958501912576 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (30137612081804385893441224048640000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((6973855550601814364417558679693783 : Int) * 47090018877819352958501912576 + (-7702864832728955658120078125 : Int) * 30137612081804385893441224048640000) * (30137612081804385893441224048640000 : Int) = (2044022057655282743220708679693783 : Int) * 30137612081804385893441224048640000 * 47090018877819352958501912576 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G027082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G027082Y * q11EdgeS005G027082P00AtanValue.lo)) = N3.frac (2044022057655282743220708679693783) (30137612081804385893441224048640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-847671317497 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-3046694573049 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082P00LogValue.lo) - (1 : Rat)) = N3.frac (-3046694573049) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (13704999256244439445000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (30137612081804385893441224048640000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-2288990702349024665889 : Int) * (-3046694573049 : Int) * (30137612081804385893441224048640000 : Int) = (6973855550606392345822256729025561 : Int) * 13704999256244439445000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G027082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082P00LogValue.lo) - (1 : Rat))) = N3.frac (6973855550606392345822256729025561) (30137612081804385893441224048640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (47090018877819352958501912576 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (1807142241215000000 : Int) * (-272797203257 : Int) * (47090018877819352958501912576 : Int) = (-7702864832672482463082109375 : Int) * 2740999851248887889 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G027082Y * q11EdgeS005G027082P00AtanValue.hi) = N3.frac (-7702864832672482463082109375) (47090018877819352958501912576) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (30137612081804385893441224048640000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (47090018877819352958501912576 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (30137612081804385893441224048640000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((6973855550606392345822256729025561 : Int) * 47090018877819352958501912576 + (-7702864832672482463082109375 : Int) * 30137612081804385893441224048640000) * (30137612081804385893441224048640000 : Int) = (2044022057696003569449706729025561 : Int) * 30137612081804385893441224048640000 * 47090018877819352958501912576 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G027082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G027082Y * q11EdgeS005G027082P00AtanValue.hi)) = N3.frac (2044022057696003569449706729025561) (30137612081804385893441224048640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (30137612081804385893441224048640000 : Nat) := by decide +kernel
  have hInt79 : (74572133111 : Int) * 30137612081804385893441224048640000 ≤ (2044022057655282743220708679693783 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (2044022057655282743220708679693783 : Int) * 1099511627776 < ((74572133111 : Int)+1) * 30137612081804385893441224048640000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G027082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G027082Y * q11EdgeS005G027082P00AtanValue.lo))) = N3.frac (74572133111) 1099511627776 := root129_rdn_cert (74572133111 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (30137612081804385893441224048640000 : Nat) := by decide +kernel
  have hInt83 : ((74572133113 : Int)-1) * 30137612081804385893441224048640000 < (2044022057696003569449706729025561 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (2044022057696003569449706729025561 : Int) * 1099511627776 ≤ (74572133113 : Int) * 30137612081804385893441224048640000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G027082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G027082Y * q11EdgeS005G027082P00AtanValue.hi))) = N3.frac (74572133113) 1099511627776 := root129_rup_cert (74572133113 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G027082P00.g.lo = N3.frac (74572133111) (1099511627776) := by simp only [q11EdgeS005G027082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (74572133111 : Int) * 1099511627776 = (74572133111 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G027082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G027082Y * q11EdgeS005G027082P00AtanValue.lo))) = q11EdgeS005G027082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G027082P00.g.hi = N3.frac (74572133113) (1099511627776) := by simp only [q11EdgeS005G027082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (74572133113 : Int) * 1099511627776 = (74572133113 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G027082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G027082Y * q11EdgeS005G027082P00AtanValue.hi))) = q11EdgeS005G027082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G027082P00.l.lo = N3.frac (-847671317497) (2199023255552) := by simp only [q11EdgeS005G027082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-847671317497 : Int) * 2199023255552 = (-847671317497 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082P00LogValue.lo) = q11EdgeS005G027082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G027082P00.l.hi = N3.frac (-847671317495) (2199023255552) := by simp only [q11EdgeS005G027082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-847671317495 : Int) * 2199023255552 = (-847671317495 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082P00LogValue.hi) = q11EdgeS005G027082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G027082P00.a.lo = N3.frac (-272797203259) (1099511627776) := by simp only [q11EdgeS005G027082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-272797203259 : Int) * 1099511627776 = (-272797203259 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G027082P00AtanValue.lo = q11EdgeS005G027082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G027082P00.a.hi = N3.frac (-272797203257) (1099511627776) := by simp only [q11EdgeS005G027082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-272797203257 : Int) * 1099511627776 = (-272797203257 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G027082P00AtanValue.hi = q11EdgeS005G027082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G027082P00_exact : edge (q11EdgeS005G027082X - pinnedEdge 0) q11EdgeS005G027082Y = q11EdgeS005G027082P00 := by
  rw [q11EdgeS005G027082P00U_exact]
  exact q11EdgeS005G027082P00AtU_exact

end Li2Lean.P0.Q11Data
end
