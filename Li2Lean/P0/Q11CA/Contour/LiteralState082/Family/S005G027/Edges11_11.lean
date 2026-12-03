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

def q11EdgeS005G027082F02U : Rat := ((35399757252323183807861 : Rat) / 13704999256244439445000)
def q11EdgeS005G027082F02LogArgument : Rat := ((1334786890522997179313122891489607535765395321 : Rat) / 187827004613660638359783856482271908025000000)
def q11EdgeS005G027082F02AtanArgument : Rat := ((35399757252323183807861 : Rat) / 9035711206075000000000)
theorem q11EdgeS005G027082F02U_exact : q11EdgeS005G027082X + frequencyEdge 2 = q11EdgeS005G027082F02U := by
  have hBridge1 : q11EdgeS005G027082X = N3.frac (1137259111712085195361) (13704999256244439445000) := by simp only [q11EdgeS005G027082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (13704999256244439445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (13704999256244439445000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1137259111712085195361 : Int) * 2 + (5 : Int) * 13704999256244439445000) * (13704999256244439445000 : Int) = (35399757252323183807861 : Int) * 13704999256244439445000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G027082X + frequencyEdge 2) = N3.frac (35399757252323183807861) (13704999256244439445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G027082F02U = N3.frac (35399757252323183807861) (13704999256244439445000) := by simp only [q11EdgeS005G027082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (13704999256244439445000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (13704999256244439445000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (35399757252323183807861 : Int) * 13704999256244439445000 = (35399757252323183807861 : Int) * 13704999256244439445000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G027082X + frequencyEdge 2) = q11EdgeS005G027082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G027082F02LogArgument_exact : q11EdgeS005G027082F02U ^ 2 + q11EdgeS005G027082Y ^ 2 = q11EdgeS005G027082F02LogArgument := by
  have hBridge1 : q11EdgeS005G027082F02U = N3.frac (35399757252323183807861) (13704999256244439445000) := by simp only [q11EdgeS005G027082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (13704999256244439445000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (13704999256244439445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (187827004613660638359783856482271908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (35399757252323183807861 : Int) * (35399757252323183807861 : Int) * (187827004613660638359783856482271908025000000 : Int) = (1253142813523407848196217266489607535765395321 : Int) * 13704999256244439445000 * 13704999256244439445000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G027082F02U * q11EdgeS005G027082F02U) = N3.frac (1253142813523407848196217266489607535765395321) (187827004613660638359783856482271908025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082F02U ^ 2) = (q11EdgeS005G027082F02U * q11EdgeS005G027082F02U) := pow_two q11EdgeS005G027082F02U
  have hBridge8 : (q11EdgeS005G027082F02U ^ 2) = N3.frac (1253142813523407848196217266489607535765395321) (187827004613660638359783856482271908025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1253142813523407848196217266489607535765395321 : Int) * 7513080184546425534391354259290876321 + (3265763079983573244676225000000000000 : Int) * 187827004613660638359783856482271908025000000) * (187827004613660638359783856482271908025000000 : Int) = (1334786890522997179313122891489607535765395321 : Int) * 187827004613660638359783856482271908025000000 * 7513080184546425534391354259290876321 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G027082F02U ^ 2) + (q11EdgeS005G027082Y ^ 2)) = N3.frac (1334786890522997179313122891489607535765395321) (187827004613660638359783856482271908025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G027082F02LogArgument = N3.frac (1334786890522997179313122891489607535765395321) (187827004613660638359783856482271908025000000) := by simp only [q11EdgeS005G027082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (187827004613660638359783856482271908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (187827004613660638359783856482271908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1334786890522997179313122891489607535765395321 : Int) * 187827004613660638359783856482271908025000000 = (1334786890522997179313122891489607535765395321 : Int) * 187827004613660638359783856482271908025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G027082F02U ^ 2) + (q11EdgeS005G027082Y ^ 2)) = q11EdgeS005G027082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G027082F02AtanArgument_exact : q11EdgeS005G027082F02U / q11EdgeS005G027082Y = q11EdgeS005G027082F02AtanArgument := by
  have hBridge1 : q11EdgeS005G027082F02U = N3.frac (35399757252323183807861) (13704999256244439445000) := by simp only [q11EdgeS005G027082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G027082Y = N3.frac (1807142241215000000) (2740999851248887889) := by simp only [q11EdgeS005G027082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (13704999256244439445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (9035711206075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1807142241215000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (35399757252323183807861 : Int) * 2740999851248887889 * (9035711206075000000000 : Int) = (35399757252323183807861 : Int) * 13704999256244439445000 * (1807142241215000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G027082F02U / q11EdgeS005G027082Y) = N3.frac (35399757252323183807861) (9035711206075000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G027082F02AtanArgument = N3.frac (35399757252323183807861) (9035711206075000000000) := by simp only [q11EdgeS005G027082F02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (9035711206075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (9035711206075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (35399757252323183807861 : Int) * 9035711206075000000000 = (35399757252323183807861 : Int) * 9035711206075000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G027082F02U / q11EdgeS005G027082Y) = q11EdgeS005G027082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G027082F02LogK : Int := 3
def q11EdgeS005G027082F02LogDown : Rat := ((244176434745 : Rat) / 274877906944)
def q11EdgeS005G027082F02LogUp : Rat := ((976705738981 : Rat) / 1099511627776)
def q11EdgeS005G027082F02LogY : Rat := ((-30701472199 : Rat) / 519054341689)
theorem q11EdgeS005G027082F02LogK_exact : logRed q11EdgeS005G027082F02LogArgument = q11EdgeS005G027082F02LogK := by
  have hBridge1 : q11EdgeS005G027082F02LogArgument = N3.frac (1334786890522997179313122891489607535765395321) (187827004613660638359783856482271908025000000) := by simp only [q11EdgeS005G027082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (187827004613660638359783856482271908025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-78153475424152446731018246512117807887700919 : Int) * 1334786890522997179313122891489607535765395321 + (555395293980974598370056626511825197345699594 : Int) * 187827004613660638359783856482271908025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G027082F02LogArgument.num = (1334786890522997179313122891489607535765395321 : Int) ∧ q11EdgeS005G027082F02LogArgument.den = (187827004613660638359783856482271908025000000 : Nat) := N3.canonical hInt2 (-78153475424152446731018246512117807887700919) (555395293980974598370056626511825197345699594) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 1334786890522997179313122891489607535765395321 := by decide +kernel
  have hInt6 : (1334786890522997179313122891489607535765395321 : Nat) < 2 ^ (149 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 1334786890522997179313122891489607535765395321 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 147 ≤ 187827004613660638359783856482271908025000000 := by decide +kernel
  have hInt9 : (187827004613660638359783856482271908025000000 : Nat) < 2 ^ (147 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 187827004613660638359783856482271908025000000 = 147 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (187827004613660638359783856482271908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (751308018454642553439135425929087632100000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1334786890522997179313122891489607535765395321 : Int) * 1 * (751308018454642553439135425929087632100000000 : Int) = (1334786890522997179313122891489607535765395321 : Int) * 187827004613660638359783856482271908025000000 * (4 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G027082F02LogArgument / pow2z (2 : Int)) = N3.frac (1334786890522997179313122891489607535765395321) (751308018454642553439135425929087632100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (751308018454642553439135425929087632100000000 : Int) := by decide +kernel
  have hInt41 : (4 : Int) * 751308018454642553439135425929087632100000000 < (1334786890522997179313122891489607535765395321 : Int) * 3 := by decide +kernel
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS005G027082F02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (149 : Int) - 147 = 2 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G027082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G027082F02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1334786890522997179313122891489607535765395321 : Int) - (Nat.log2 187827004613660638359783856482271908025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS005G027082F02LogArgument (2) he hBridge42
theorem q11EdgeS005G027082F02LogDown_exact : rdn (q11EdgeS005G027082F02LogArgument / pow2z q11EdgeS005G027082F02LogK) = q11EdgeS005G027082F02LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G027082F02LogK = pow2z (3 : Int) := by simp only [q11EdgeS005G027082F02LogK]
  have hBridge8 : pow2z q11EdgeS005G027082F02LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082F02LogArgument = N3.frac (1334786890522997179313122891489607535765395321) (187827004613660638359783856482271908025000000) := by simp only [q11EdgeS005G027082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (187827004613660638359783856482271908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1502616036909285106878270851858175264200000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1334786890522997179313122891489607535765395321 : Int) * 1 * (1502616036909285106878270851858175264200000000 : Int) = (1334786890522997179313122891489607535765395321 : Int) * 187827004613660638359783856482271908025000000 * (8 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G027082F02LogArgument / pow2z q11EdgeS005G027082F02LogK) = N3.frac (1334786890522997179313122891489607535765395321) (1502616036909285106878270851858175264200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1502616036909285106878270851858175264200000000 : Nat) := by decide +kernel
  have hInt17 : (976705738980 : Int) * 1502616036909285106878270851858175264200000000 ≤ (1334786890522997179313122891489607535765395321 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (1334786890522997179313122891489607535765395321 : Int) * 1099511627776 < ((976705738980 : Int)+1) * 1502616036909285106878270851858175264200000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G027082F02LogArgument / pow2z q11EdgeS005G027082F02LogK)) = N3.frac (976705738980) 1099511627776 := root129_rdn_cert (976705738980 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G027082F02LogDown = N3.frac (244176434745) (274877906944) := by simp only [q11EdgeS005G027082F02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (976705738980 : Int) * 274877906944 = (244176434745 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G027082F02LogArgument / pow2z q11EdgeS005G027082F02LogK)) = q11EdgeS005G027082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G027082F02LogUp_exact : rup (q11EdgeS005G027082F02LogArgument / pow2z q11EdgeS005G027082F02LogK) = q11EdgeS005G027082F02LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G027082F02LogK = pow2z (3 : Int) := by simp only [q11EdgeS005G027082F02LogK]
  have hBridge8 : pow2z q11EdgeS005G027082F02LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082F02LogArgument = N3.frac (1334786890522997179313122891489607535765395321) (187827004613660638359783856482271908025000000) := by simp only [q11EdgeS005G027082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (187827004613660638359783856482271908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1502616036909285106878270851858175264200000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1334786890522997179313122891489607535765395321 : Int) * 1 * (1502616036909285106878270851858175264200000000 : Int) = (1334786890522997179313122891489607535765395321 : Int) * 187827004613660638359783856482271908025000000 * (8 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G027082F02LogArgument / pow2z q11EdgeS005G027082F02LogK) = N3.frac (1334786890522997179313122891489607535765395321) (1502616036909285106878270851858175264200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1502616036909285106878270851858175264200000000 : Nat) := by decide +kernel
  have hInt17 : ((976705738981 : Int)-1) * 1502616036909285106878270851858175264200000000 < (1334786890522997179313122891489607535765395321 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (1334786890522997179313122891489607535765395321 : Int) * 1099511627776 ≤ (976705738981 : Int) * 1502616036909285106878270851858175264200000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G027082F02LogArgument / pow2z q11EdgeS005G027082F02LogK)) = N3.frac (976705738981) 1099511627776 := root129_rup_cert (976705738981 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G027082F02LogUp = N3.frac (976705738981) (1099511627776) := by simp only [q11EdgeS005G027082F02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (976705738981 : Int) * 1099511627776 = (976705738981 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G027082F02LogArgument / pow2z q11EdgeS005G027082F02LogK)) = q11EdgeS005G027082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G027082F02LogY_exact : logCoordinate q11EdgeS005G027082F02LogDown = q11EdgeS005G027082F02LogY := by
  have hBridge1 : q11EdgeS005G027082F02LogDown = N3.frac (244176434745) (274877906944) := by simp only [q11EdgeS005G027082F02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((244176434745 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-30701472199 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G027082F02LogDown - (1 : Rat)) = N3.frac (-30701472199) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((244176434745 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (519054341689 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G027082F02LogDown + (1 : Rat)) = N3.frac (519054341689) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (519054341689 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (519054341689 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-30701472199 : Int) * 274877906944 * (519054341689 : Int) = (-30701472199 : Int) * 274877906944 * (519054341689 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G027082F02LogDown - (1 : Rat)) / (q11EdgeS005G027082F02LogDown + (1 : Rat))) = N3.frac (-30701472199) (519054341689) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G027082F02LogDown = ((q11EdgeS005G027082F02LogDown - (1 : Rat)) / (q11EdgeS005G027082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G027082F02LogDown = N3.frac (-30701472199) (519054341689) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G027082F02LogY = N3.frac (-30701472199) (519054341689) := by simp only [q11EdgeS005G027082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (519054341689 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (519054341689 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-30701472199 : Int) * 519054341689 = (-30701472199 : Int) * 519054341689 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G027082F02LogDown = q11EdgeS005G027082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G027082F02LogH0 : Rat := ((4924234900227955065861030333951028762291949664455911376088349884331115594973837294701533045472689278813446444880498594988 : Rat) / 4918486910463678099489401326966930008099854425847085518775479083435827965990570937588701008168086124839532236334150137465)
def q11EdgeS005G027082F02LogH1 : Rat := ((6098142708710693488092418857073614946771404784843955929108050824752789192415230490853796921138723 : Rat) / 18256009948606340546939720451564127080739586996698970672836390027810530141739142371566369742318665)
def q11EdgeS005G027082F02LogH2 : Rat := ((13586171790386134821992217583995880905146128701260525606799569054351318368 : Rat) / 67761062560639072659539250970434465421529300556456368561650900751722115865)
def q11EdgeS005G027082F02LogH3 : Rat := ((7205598255970551627554153426553007842205034090639 : Rat) / 50301918242516744003593204263925161026161092081813)
def q11EdgeS005G027082F02LogH4 : Rat := ((2972074729444886526160340 : Rat) / 26672323552993915173899379)
def q11EdgeS005G027082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G027082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G027082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G027082F02LogP1 : Rat := ((942580395185969895601 : Rat) / 269417409626201163372721)
def q11EdgeS005G027082F02LogP2 : Rat := ((888457801388939180341983486859846839151201 : Rat) / 72585740609692271289456283209127216487966943841)
def q11EdgeS005G027082F02LogP3 : Rat := ((837442905539244245807918042292168923815232175300193689423766801 : Rat) / 19555862210862647232190260020327407048060404200997508964401414358361361)
def q11EdgeS005G027082F02LogP4 : Rat := ((789357264848867698930035839432717789840725408312941061607714584931683324830139742401 : Rat) / 5268689739857529739376542698864105939607384414631737567918150080176199175105091593525647833281)
def q11EdgeS005G027082F02LogP5 : Rat := ((744032682644162019096049091909727574734088868894523432063984695276619906909256621933386487347555003078001 : Rat) / 1419476741836559336071977294939950940288558275857744738463341726821306772291651064239163350120659776288465291871327601)
def q11EdgeS005G027082F02LogP6 : Rat := ((701310620038011560718618271315083939749272396797352542215797058289378475852045137762409891493190708913897309715416079629773601 : Rat) / 382431746810245704917845363170394659020731826346053042370862476440632175451695407810780299209336270604976500781881065384578671151773057772321)
theorem q11EdgeS005G027082F02LogH6_exact : hsum (q11EdgeS005G027082F02LogY ^ 2) 6 0 = q11EdgeS005G027082F02LogH6 := by
  have hBridge1 : q11EdgeS005G027082F02LogY = N3.frac (-30701472199) (519054341689) := by simp only [q11EdgeS005G027082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (519054341689 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (519054341689 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (269417409626201163372721 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-30701472199 : Int) * (-30701472199 : Int) * (269417409626201163372721 : Int) = (942580395185969895601 : Int) * 519054341689 * 519054341689 := by decide +kernel
  have hBridge6 : (q11EdgeS005G027082F02LogY * q11EdgeS005G027082F02LogY) = N3.frac (942580395185969895601) (269417409626201163372721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082F02LogY ^ 2) = (q11EdgeS005G027082F02LogY * q11EdgeS005G027082F02LogY) := pow_two q11EdgeS005G027082F02LogY
  have hBridge8 : (q11EdgeS005G027082F02LogY ^ 2) = N3.frac (942580395185969895601) (269417409626201163372721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082F02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G027082F02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G027082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G027082F02LogH5_exact : hsum (q11EdgeS005G027082F02LogY ^ 2) 5 1 = q11EdgeS005G027082F02LogH5 := by
  have hBridge1 : q11EdgeS005G027082F02LogY = N3.frac (-30701472199) (519054341689) := by simp only [q11EdgeS005G027082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (519054341689 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (519054341689 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (269417409626201163372721 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-30701472199 : Int) * (-30701472199 : Int) * (269417409626201163372721 : Int) = (942580395185969895601 : Int) * 519054341689 * 519054341689 := by decide +kernel
  have hBridge6 : (q11EdgeS005G027082F02LogY * q11EdgeS005G027082F02LogY) = N3.frac (942580395185969895601) (269417409626201163372721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082F02LogY ^ 2) = (q11EdgeS005G027082F02LogY * q11EdgeS005G027082F02LogY) := pow_two q11EdgeS005G027082F02LogY
  have hBridge8 : (q11EdgeS005G027082F02LogY ^ 2) = N3.frac (942580395185969895601) (269417409626201163372721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082F02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G027082F02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G027082F02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G027082F02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (269417409626201163372721 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (942580395185969895601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 269417409626201163372721 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G027082F02LogY ^ 2) * q11EdgeS005G027082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G027082F02LogY ^ 2) * q11EdgeS005G027082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G027082F02LogY ^ 2) * q11EdgeS005G027082F02LogH6)) = q11EdgeS005G027082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G027082F02LogY ^ 2) 5 0 q11EdgeS005G027082F02LogH6 q11EdgeS005G027082F02LogH5 q11EdgeS005G027082F02LogH6_exact hBridge32
theorem q11EdgeS005G027082F02LogH4_exact : hsum (q11EdgeS005G027082F02LogY ^ 2) 4 2 = q11EdgeS005G027082F02LogH4 := by
  have hBridge1 : q11EdgeS005G027082F02LogY = N3.frac (-30701472199) (519054341689) := by simp only [q11EdgeS005G027082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (519054341689 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (519054341689 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (269417409626201163372721 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-30701472199 : Int) * (-30701472199 : Int) * (269417409626201163372721 : Int) = (942580395185969895601 : Int) * 519054341689 * 519054341689 := by decide +kernel
  have hBridge6 : (q11EdgeS005G027082F02LogY * q11EdgeS005G027082F02LogY) = N3.frac (942580395185969895601) (269417409626201163372721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082F02LogY ^ 2) = (q11EdgeS005G027082F02LogY * q11EdgeS005G027082F02LogY) := pow_two q11EdgeS005G027082F02LogY
  have hBridge8 : (q11EdgeS005G027082F02LogY ^ 2) = N3.frac (942580395185969895601) (269417409626201163372721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082F02LogH4 = N3.frac (2972074729444886526160340) (26672323552993915173899379) := by simp only [q11EdgeS005G027082F02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G027082F02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G027082F02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (269417409626201163372721 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2963591505888212797099931 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (942580395185969895601 : Int) * (1 : Int) * (2963591505888212797099931 : Int) = (942580395185969895601 : Int) * 269417409626201163372721 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G027082F02LogY ^ 2) * q11EdgeS005G027082F02LogH5) = N3.frac (942580395185969895601) (2963591505888212797099931) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2963591505888212797099931 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (26672323552993915173899379 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2963591505888212797099931 + (942580395185969895601 : Int) * 9) * (26672323552993915173899379 : Int) = (2972074729444886526160340 : Int) * 9 * 2963591505888212797099931 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G027082F02LogY ^ 2) * q11EdgeS005G027082F02LogH5)) = N3.frac (2972074729444886526160340) (26672323552993915173899379) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (26672323552993915173899379 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (26672323552993915173899379 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2972074729444886526160340 : Int) * 26672323552993915173899379 = (2972074729444886526160340 : Int) * 26672323552993915173899379 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G027082F02LogY ^ 2) * q11EdgeS005G027082F02LogH5)) = q11EdgeS005G027082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G027082F02LogY ^ 2) 4 1 q11EdgeS005G027082F02LogH5 q11EdgeS005G027082F02LogH4 q11EdgeS005G027082F02LogH5_exact hBridge32
theorem q11EdgeS005G027082F02LogH3_exact : hsum (q11EdgeS005G027082F02LogY ^ 2) 3 3 = q11EdgeS005G027082F02LogH3 := by
  have hBridge1 : q11EdgeS005G027082F02LogY = N3.frac (-30701472199) (519054341689) := by simp only [q11EdgeS005G027082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (519054341689 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (519054341689 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (269417409626201163372721 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-30701472199 : Int) * (-30701472199 : Int) * (269417409626201163372721 : Int) = (942580395185969895601 : Int) * 519054341689 * 519054341689 := by decide +kernel
  have hBridge6 : (q11EdgeS005G027082F02LogY * q11EdgeS005G027082F02LogY) = N3.frac (942580395185969895601) (269417409626201163372721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082F02LogY ^ 2) = (q11EdgeS005G027082F02LogY * q11EdgeS005G027082F02LogY) := pow_two q11EdgeS005G027082F02LogY
  have hBridge8 : (q11EdgeS005G027082F02LogY ^ 2) = N3.frac (942580395185969895601) (269417409626201163372721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082F02LogH3 = N3.frac (7205598255970551627554153426553007842205034090639) (50301918242516744003593204263925161026161092081813) := by simp only [q11EdgeS005G027082F02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G027082F02LogH4 = N3.frac (2972074729444886526160340) (26672323552993915173899379) := by simp only [q11EdgeS005G027082F02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (269417409626201163372721 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (26672323552993915173899379 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (7185988320359534857656172037703594432308727440259 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (942580395185969895601 : Int) * (2972074729444886526160340 : Int) * (7185988320359534857656172037703594432308727440259 : Int) = (2801419373002395699711626978487629985186664340 : Int) * 269417409626201163372721 * 26672323552993915173899379 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G027082F02LogY ^ 2) * q11EdgeS005G027082F02LogH4) = N3.frac (2801419373002395699711626978487629985186664340) (7185988320359534857656172037703594432308727440259) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (7185988320359534857656172037703594432308727440259 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (50301918242516744003593204263925161026161092081813 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 7185988320359534857656172037703594432308727440259 + (2801419373002395699711626978487629985186664340 : Int) * 7) * (50301918242516744003593204263925161026161092081813 : Int) = (7205598255970551627554153426553007842205034090639 : Int) * 7 * 7185988320359534857656172037703594432308727440259 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G027082F02LogY ^ 2) * q11EdgeS005G027082F02LogH4)) = N3.frac (7205598255970551627554153426553007842205034090639) (50301918242516744003593204263925161026161092081813) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (50301918242516744003593204263925161026161092081813 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (50301918242516744003593204263925161026161092081813 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (7205598255970551627554153426553007842205034090639 : Int) * 50301918242516744003593204263925161026161092081813 = (7205598255970551627554153426553007842205034090639 : Int) * 50301918242516744003593204263925161026161092081813 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G027082F02LogY ^ 2) * q11EdgeS005G027082F02LogH4)) = q11EdgeS005G027082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G027082F02LogY ^ 2) 3 2 q11EdgeS005G027082F02LogH4 q11EdgeS005G027082F02LogH3 q11EdgeS005G027082F02LogH4_exact hBridge32
theorem q11EdgeS005G027082F02LogH2_exact : hsum (q11EdgeS005G027082F02LogY ^ 2) 2 4 = q11EdgeS005G027082F02LogH2 := by
  have hBridge1 : q11EdgeS005G027082F02LogY = N3.frac (-30701472199) (519054341689) := by simp only [q11EdgeS005G027082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (519054341689 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (519054341689 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (269417409626201163372721 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-30701472199 : Int) * (-30701472199 : Int) * (269417409626201163372721 : Int) = (942580395185969895601 : Int) * 519054341689 * 519054341689 := by decide +kernel
  have hBridge6 : (q11EdgeS005G027082F02LogY * q11EdgeS005G027082F02LogY) = N3.frac (942580395185969895601) (269417409626201163372721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082F02LogY ^ 2) = (q11EdgeS005G027082F02LogY * q11EdgeS005G027082F02LogY) := pow_two q11EdgeS005G027082F02LogY
  have hBridge8 : (q11EdgeS005G027082F02LogY ^ 2) = N3.frac (942580395185969895601) (269417409626201163372721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082F02LogH2 = N3.frac (13586171790386134821992217583995880905146128701260525606799569054351318368) (67761062560639072659539250970434465421529300556456368561650900751722115865) := by simp only [q11EdgeS005G027082F02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G027082F02LogH3 = N3.frac (7205598255970551627554153426553007842205034090639) (50301918242516744003593204263925161026161092081813) := by simp only [q11EdgeS005G027082F02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (269417409626201163372721 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (50301918242516744003593204263925161026161092081813 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (13552212512127814531907850194086893084305860111291273712330180150344423173 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (942580395185969895601 : Int) * (7205598255970551627554153426553007842205034090639 : Int) * (13552212512127814531907850194086893084305860111291273712330180150344423173 : Int) = (6791855651664058016873477981797564168053717993850378893877780801379039 : Int) * 269417409626201163372721 * 50301918242516744003593204263925161026161092081813 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G027082F02LogY ^ 2) * q11EdgeS005G027082F02LogH3) = N3.frac (6791855651664058016873477981797564168053717993850378893877780801379039) (13552212512127814531907850194086893084305860111291273712330180150344423173) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (13552212512127814531907850194086893084305860111291273712330180150344423173 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (67761062560639072659539250970434465421529300556456368561650900751722115865 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 13552212512127814531907850194086893084305860111291273712330180150344423173 + (6791855651664058016873477981797564168053717993850378893877780801379039 : Int) * 5) * (67761062560639072659539250970434465421529300556456368561650900751722115865 : Int) = (13586171790386134821992217583995880905146128701260525606799569054351318368 : Int) * 5 * 13552212512127814531907850194086893084305860111291273712330180150344423173 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G027082F02LogY ^ 2) * q11EdgeS005G027082F02LogH3)) = N3.frac (13586171790386134821992217583995880905146128701260525606799569054351318368) (67761062560639072659539250970434465421529300556456368561650900751722115865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (67761062560639072659539250970434465421529300556456368561650900751722115865 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (67761062560639072659539250970434465421529300556456368561650900751722115865 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (13586171790386134821992217583995880905146128701260525606799569054351318368 : Int) * 67761062560639072659539250970434465421529300556456368561650900751722115865 = (13586171790386134821992217583995880905146128701260525606799569054351318368 : Int) * 67761062560639072659539250970434465421529300556456368561650900751722115865 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G027082F02LogY ^ 2) * q11EdgeS005G027082F02LogH3)) = q11EdgeS005G027082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G027082F02LogY ^ 2) 2 3 q11EdgeS005G027082F02LogH3 q11EdgeS005G027082F02LogH2 q11EdgeS005G027082F02LogH3_exact hBridge32
theorem q11EdgeS005G027082F02LogH1_exact : hsum (q11EdgeS005G027082F02LogY ^ 2) 1 5 = q11EdgeS005G027082F02LogH1 := by
  have hBridge1 : q11EdgeS005G027082F02LogY = N3.frac (-30701472199) (519054341689) := by simp only [q11EdgeS005G027082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (519054341689 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (519054341689 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (269417409626201163372721 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-30701472199 : Int) * (-30701472199 : Int) * (269417409626201163372721 : Int) = (942580395185969895601 : Int) * 519054341689 * 519054341689 := by decide +kernel
  have hBridge6 : (q11EdgeS005G027082F02LogY * q11EdgeS005G027082F02LogY) = N3.frac (942580395185969895601) (269417409626201163372721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082F02LogY ^ 2) = (q11EdgeS005G027082F02LogY * q11EdgeS005G027082F02LogY) := pow_two q11EdgeS005G027082F02LogY
  have hBridge8 : (q11EdgeS005G027082F02LogY ^ 2) = N3.frac (942580395185969895601) (269417409626201163372721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082F02LogH1 = N3.frac (6098142708710693488092418857073614946771404784843955929108050824752789192415230490853796921138723) (18256009948606340546939720451564127080739586996698970672836390027810530141739142371566369742318665) := by simp only [q11EdgeS005G027082F02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G027082F02LogH2 = N3.frac (13586171790386134821992217583995880905146128701260525606799569054351318368) (67761062560639072659539250970434465421529300556456368561650900751722115865) := by simp only [q11EdgeS005G027082F02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (269417409626201163372721 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (67761062560639072659539250970434465421529300556456368561650900751722115865 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (18256009948606340546939720451564127080739586996698970672836390027810530141739142371566369742318665 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (942580395185969895601 : Int) * (13586171790386134821992217583995880905146128701260525606799569054351318368 : Int) * (18256009948606340546939720451564127080739586996698970672836390027810530141739142371566369742318665 : Int) = (12806059175246639112512039885572586524875785944299038162587482149279145168849700331673673699168 : Int) * 269417409626201163372721 * 67761062560639072659539250970434465421529300556456368561650900751722115865 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G027082F02LogY ^ 2) * q11EdgeS005G027082F02LogH2) = N3.frac (12806059175246639112512039885572586524875785944299038162587482149279145168849700331673673699168) (18256009948606340546939720451564127080739586996698970672836390027810530141739142371566369742318665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (18256009948606340546939720451564127080739586996698970672836390027810530141739142371566369742318665 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (18256009948606340546939720451564127080739586996698970672836390027810530141739142371566369742318665 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 18256009948606340546939720451564127080739586996698970672836390027810530141739142371566369742318665 + (12806059175246639112512039885572586524875785944299038162587482149279145168849700331673673699168 : Int) * 3) * (18256009948606340546939720451564127080739586996698970672836390027810530141739142371566369742318665 : Int) = (6098142708710693488092418857073614946771404784843955929108050824752789192415230490853796921138723 : Int) * 3 * 18256009948606340546939720451564127080739586996698970672836390027810530141739142371566369742318665 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G027082F02LogY ^ 2) * q11EdgeS005G027082F02LogH2)) = N3.frac (6098142708710693488092418857073614946771404784843955929108050824752789192415230490853796921138723) (18256009948606340546939720451564127080739586996698970672836390027810530141739142371566369742318665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18256009948606340546939720451564127080739586996698970672836390027810530141739142371566369742318665 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (18256009948606340546939720451564127080739586996698970672836390027810530141739142371566369742318665 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (6098142708710693488092418857073614946771404784843955929108050824752789192415230490853796921138723 : Int) * 18256009948606340546939720451564127080739586996698970672836390027810530141739142371566369742318665 = (6098142708710693488092418857073614946771404784843955929108050824752789192415230490853796921138723 : Int) * 18256009948606340546939720451564127080739586996698970672836390027810530141739142371566369742318665 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G027082F02LogY ^ 2) * q11EdgeS005G027082F02LogH2)) = q11EdgeS005G027082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G027082F02LogY ^ 2) 1 4 q11EdgeS005G027082F02LogH2 q11EdgeS005G027082F02LogH1 q11EdgeS005G027082F02LogH2_exact hBridge32
theorem q11EdgeS005G027082F02LogH0_exact : hsum (q11EdgeS005G027082F02LogY ^ 2) 0 6 = q11EdgeS005G027082F02LogH0 := by
  have hBridge1 : q11EdgeS005G027082F02LogY = N3.frac (-30701472199) (519054341689) := by simp only [q11EdgeS005G027082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (519054341689 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (519054341689 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (269417409626201163372721 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-30701472199 : Int) * (-30701472199 : Int) * (269417409626201163372721 : Int) = (942580395185969895601 : Int) * 519054341689 * 519054341689 := by decide +kernel
  have hBridge6 : (q11EdgeS005G027082F02LogY * q11EdgeS005G027082F02LogY) = N3.frac (942580395185969895601) (269417409626201163372721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082F02LogY ^ 2) = (q11EdgeS005G027082F02LogY * q11EdgeS005G027082F02LogY) := pow_two q11EdgeS005G027082F02LogY
  have hBridge8 : (q11EdgeS005G027082F02LogY ^ 2) = N3.frac (942580395185969895601) (269417409626201163372721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082F02LogH0 = N3.frac (4924234900227955065861030333951028762291949664455911376088349884331115594973837294701533045472689278813446444880498594988) (4918486910463678099489401326966930008099854425847085518775479083435827965990570937588701008168086124839532236334150137465) := by simp only [q11EdgeS005G027082F02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G027082F02LogH1 = N3.frac (6098142708710693488092418857073614946771404784843955929108050824752789192415230490853796921138723) (18256009948606340546939720451564127080739586996698970672836390027810530141739142371566369742318665) := by simp only [q11EdgeS005G027082F02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (269417409626201163372721 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (18256009948606340546939720451564127080739586996698970672836390027810530141739142371566369742318665 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4918486910463678099489401326966930008099854425847085518775479083435827965990570937588701008168086124839532236334150137465 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (942580395185969895601 : Int) * (6098142708710693488092418857073614946771404784843955929108050824752789192415230490853796921138723 : Int) * (4918486910463678099489401326966930008099854425847085518775479083435827965990570937588701008168086124839532236334150137465 : Int) = (5747989764276966371629006984098754192095238608825857312870800895287628983266357112832037304603153973914208546348457523 : Int) * 269417409626201163372721 * 18256009948606340546939720451564127080739586996698970672836390027810530141739142371566369742318665 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G027082F02LogY ^ 2) * q11EdgeS005G027082F02LogH1) = N3.frac (5747989764276966371629006984098754192095238608825857312870800895287628983266357112832037304603153973914208546348457523) (4918486910463678099489401326966930008099854425847085518775479083435827965990570937588701008168086124839532236334150137465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4918486910463678099489401326966930008099854425847085518775479083435827965990570937588701008168086124839532236334150137465 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (4918486910463678099489401326966930008099854425847085518775479083435827965990570937588701008168086124839532236334150137465 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 4918486910463678099489401326966930008099854425847085518775479083435827965990570937588701008168086124839532236334150137465 + (5747989764276966371629006984098754192095238608825857312870800895287628983266357112832037304603153973914208546348457523 : Int) * 1) * (4918486910463678099489401326966930008099854425847085518775479083435827965990570937588701008168086124839532236334150137465 : Int) = (4924234900227955065861030333951028762291949664455911376088349884331115594973837294701533045472689278813446444880498594988 : Int) * 1 * 4918486910463678099489401326966930008099854425847085518775479083435827965990570937588701008168086124839532236334150137465 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G027082F02LogY ^ 2) * q11EdgeS005G027082F02LogH1)) = N3.frac (4924234900227955065861030333951028762291949664455911376088349884331115594973837294701533045472689278813446444880498594988) (4918486910463678099489401326966930008099854425847085518775479083435827965990570937588701008168086124839532236334150137465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4918486910463678099489401326966930008099854425847085518775479083435827965990570937588701008168086124839532236334150137465 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4918486910463678099489401326966930008099854425847085518775479083435827965990570937588701008168086124839532236334150137465 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (4924234900227955065861030333951028762291949664455911376088349884331115594973837294701533045472689278813446444880498594988 : Int) * 4918486910463678099489401326966930008099854425847085518775479083435827965990570937588701008168086124839532236334150137465 = (4924234900227955065861030333951028762291949664455911376088349884331115594973837294701533045472689278813446444880498594988 : Int) * 4918486910463678099489401326966930008099854425847085518775479083435827965990570937588701008168086124839532236334150137465 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G027082F02LogY ^ 2) * q11EdgeS005G027082F02LogH1)) = q11EdgeS005G027082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G027082F02LogY ^ 2) 0 5 q11EdgeS005G027082F02LogH1 q11EdgeS005G027082F02LogH0 q11EdgeS005G027082F02LogH1_exact hBridge32
theorem q11EdgeS005G027082F02LogP0_exact : (q11EdgeS005G027082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G027082F02LogP0 := by
  have hBridge1 : q11EdgeS005G027082F02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G027082F02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G027082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G027082F02LogP1_exact : (q11EdgeS005G027082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G027082F02LogP1 := by
  have hBridge1 : q11EdgeS005G027082F02LogP1 = N3.frac (942580395185969895601) (269417409626201163372721) := by simp only [q11EdgeS005G027082F02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G027082F02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G027082F02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G027082F02LogY = N3.frac (-30701472199) (519054341689) := by simp only [q11EdgeS005G027082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (519054341689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (519054341689 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (269417409626201163372721 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-30701472199 : Int) * (-30701472199 : Int) * (269417409626201163372721 : Int) = (942580395185969895601 : Int) * 519054341689 * 519054341689 := by decide +kernel
  have hBridge8 : (q11EdgeS005G027082F02LogY * q11EdgeS005G027082F02LogY) = N3.frac (942580395185969895601) (269417409626201163372721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082F02LogY ^ 2) = (q11EdgeS005G027082F02LogY * q11EdgeS005G027082F02LogY) := pow_two q11EdgeS005G027082F02LogY
  have hBridge10 : (q11EdgeS005G027082F02LogY ^ 2) = N3.frac (942580395185969895601) (269417409626201163372721) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (269417409626201163372721 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (269417409626201163372721 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (942580395185969895601 : Int) * (269417409626201163372721 : Int) = (942580395185969895601 : Int) * 1 * 269417409626201163372721 := by decide +kernel
  have hBridge15 : (q11EdgeS005G027082F02LogP0 * (q11EdgeS005G027082F02LogY ^ 2)) = N3.frac (942580395185969895601) (269417409626201163372721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (269417409626201163372721 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (269417409626201163372721 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (942580395185969895601 : Int) * 269417409626201163372721 = (942580395185969895601 : Int) * 269417409626201163372721 := by decide +kernel
  have hBridge19 : (q11EdgeS005G027082F02LogP0 * (q11EdgeS005G027082F02LogY ^ 2)) = q11EdgeS005G027082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082F02LogY ^ 2) 0 q11EdgeS005G027082F02LogP0 q11EdgeS005G027082F02LogP1 q11EdgeS005G027082F02LogP0_exact hBridge19
theorem q11EdgeS005G027082F02LogP2_exact : (q11EdgeS005G027082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G027082F02LogP2 := by
  have hBridge1 : q11EdgeS005G027082F02LogP2 = N3.frac (888457801388939180341983486859846839151201) (72585740609692271289456283209127216487966943841) := by simp only [q11EdgeS005G027082F02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G027082F02LogP1 = N3.frac (942580395185969895601) (269417409626201163372721) := by simp only [q11EdgeS005G027082F02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G027082F02LogY = N3.frac (-30701472199) (519054341689) := by simp only [q11EdgeS005G027082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (519054341689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (519054341689 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (269417409626201163372721 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-30701472199 : Int) * (-30701472199 : Int) * (269417409626201163372721 : Int) = (942580395185969895601 : Int) * 519054341689 * 519054341689 := by decide +kernel
  have hBridge8 : (q11EdgeS005G027082F02LogY * q11EdgeS005G027082F02LogY) = N3.frac (942580395185969895601) (269417409626201163372721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082F02LogY ^ 2) = (q11EdgeS005G027082F02LogY * q11EdgeS005G027082F02LogY) := pow_two q11EdgeS005G027082F02LogY
  have hBridge10 : (q11EdgeS005G027082F02LogY ^ 2) = N3.frac (942580395185969895601) (269417409626201163372721) := hBridge9.trans hBridge8
  have hInt11 : (269417409626201163372721 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (269417409626201163372721 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (72585740609692271289456283209127216487966943841 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (942580395185969895601 : Int) * (942580395185969895601 : Int) * (72585740609692271289456283209127216487966943841 : Int) = (888457801388939180341983486859846839151201 : Int) * 269417409626201163372721 * 269417409626201163372721 := by decide +kernel
  have hBridge15 : (q11EdgeS005G027082F02LogP1 * (q11EdgeS005G027082F02LogY ^ 2)) = N3.frac (888457801388939180341983486859846839151201) (72585740609692271289456283209127216487966943841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (72585740609692271289456283209127216487966943841 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (72585740609692271289456283209127216487966943841 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (888457801388939180341983486859846839151201 : Int) * 72585740609692271289456283209127216487966943841 = (888457801388939180341983486859846839151201 : Int) * 72585740609692271289456283209127216487966943841 := by decide +kernel
  have hBridge19 : (q11EdgeS005G027082F02LogP1 * (q11EdgeS005G027082F02LogY ^ 2)) = q11EdgeS005G027082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082F02LogY ^ 2) 1 q11EdgeS005G027082F02LogP1 q11EdgeS005G027082F02LogP2 q11EdgeS005G027082F02LogP1_exact hBridge19
theorem q11EdgeS005G027082F02LogP3_exact : (q11EdgeS005G027082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G027082F02LogP3 := by
  have hBridge1 : q11EdgeS005G027082F02LogP3 = N3.frac (837442905539244245807918042292168923815232175300193689423766801) (19555862210862647232190260020327407048060404200997508964401414358361361) := by simp only [q11EdgeS005G027082F02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G027082F02LogP2 = N3.frac (888457801388939180341983486859846839151201) (72585740609692271289456283209127216487966943841) := by simp only [q11EdgeS005G027082F02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G027082F02LogY = N3.frac (-30701472199) (519054341689) := by simp only [q11EdgeS005G027082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (519054341689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (519054341689 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (269417409626201163372721 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-30701472199 : Int) * (-30701472199 : Int) * (269417409626201163372721 : Int) = (942580395185969895601 : Int) * 519054341689 * 519054341689 := by decide +kernel
  have hBridge8 : (q11EdgeS005G027082F02LogY * q11EdgeS005G027082F02LogY) = N3.frac (942580395185969895601) (269417409626201163372721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082F02LogY ^ 2) = (q11EdgeS005G027082F02LogY * q11EdgeS005G027082F02LogY) := pow_two q11EdgeS005G027082F02LogY
  have hBridge10 : (q11EdgeS005G027082F02LogY ^ 2) = N3.frac (942580395185969895601) (269417409626201163372721) := hBridge9.trans hBridge8
  have hInt11 : (72585740609692271289456283209127216487966943841 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (269417409626201163372721 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (19555862210862647232190260020327407048060404200997508964401414358361361 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (888457801388939180341983486859846839151201 : Int) * (942580395185969895601 : Int) * (19555862210862647232190260020327407048060404200997508964401414358361361 : Int) = (837442905539244245807918042292168923815232175300193689423766801 : Int) * 72585740609692271289456283209127216487966943841 * 269417409626201163372721 := by decide +kernel
  have hBridge15 : (q11EdgeS005G027082F02LogP2 * (q11EdgeS005G027082F02LogY ^ 2)) = N3.frac (837442905539244245807918042292168923815232175300193689423766801) (19555862210862647232190260020327407048060404200997508964401414358361361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19555862210862647232190260020327407048060404200997508964401414358361361 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (19555862210862647232190260020327407048060404200997508964401414358361361 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (837442905539244245807918042292168923815232175300193689423766801 : Int) * 19555862210862647232190260020327407048060404200997508964401414358361361 = (837442905539244245807918042292168923815232175300193689423766801 : Int) * 19555862210862647232190260020327407048060404200997508964401414358361361 := by decide +kernel
  have hBridge19 : (q11EdgeS005G027082F02LogP2 * (q11EdgeS005G027082F02LogY ^ 2)) = q11EdgeS005G027082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082F02LogY ^ 2) 2 q11EdgeS005G027082F02LogP2 q11EdgeS005G027082F02LogP3 q11EdgeS005G027082F02LogP2_exact hBridge19
theorem q11EdgeS005G027082F02LogP4_exact : (q11EdgeS005G027082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G027082F02LogP4 := by
  have hBridge1 : q11EdgeS005G027082F02LogP4 = N3.frac (789357264848867698930035839432717789840725408312941061607714584931683324830139742401) (5268689739857529739376542698864105939607384414631737567918150080176199175105091593525647833281) := by simp only [q11EdgeS005G027082F02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G027082F02LogP3 = N3.frac (837442905539244245807918042292168923815232175300193689423766801) (19555862210862647232190260020327407048060404200997508964401414358361361) := by simp only [q11EdgeS005G027082F02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G027082F02LogY = N3.frac (-30701472199) (519054341689) := by simp only [q11EdgeS005G027082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (519054341689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (519054341689 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (269417409626201163372721 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-30701472199 : Int) * (-30701472199 : Int) * (269417409626201163372721 : Int) = (942580395185969895601 : Int) * 519054341689 * 519054341689 := by decide +kernel
  have hBridge8 : (q11EdgeS005G027082F02LogY * q11EdgeS005G027082F02LogY) = N3.frac (942580395185969895601) (269417409626201163372721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082F02LogY ^ 2) = (q11EdgeS005G027082F02LogY * q11EdgeS005G027082F02LogY) := pow_two q11EdgeS005G027082F02LogY
  have hBridge10 : (q11EdgeS005G027082F02LogY ^ 2) = N3.frac (942580395185969895601) (269417409626201163372721) := hBridge9.trans hBridge8
  have hInt11 : (19555862210862647232190260020327407048060404200997508964401414358361361 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (269417409626201163372721 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5268689739857529739376542698864105939607384414631737567918150080176199175105091593525647833281 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (837442905539244245807918042292168923815232175300193689423766801 : Int) * (942580395185969895601 : Int) * (5268689739857529739376542698864105939607384414631737567918150080176199175105091593525647833281 : Int) = (789357264848867698930035839432717789840725408312941061607714584931683324830139742401 : Int) * 19555862210862647232190260020327407048060404200997508964401414358361361 * 269417409626201163372721 := by decide +kernel
  have hBridge15 : (q11EdgeS005G027082F02LogP3 * (q11EdgeS005G027082F02LogY ^ 2)) = N3.frac (789357264848867698930035839432717789840725408312941061607714584931683324830139742401) (5268689739857529739376542698864105939607384414631737567918150080176199175105091593525647833281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5268689739857529739376542698864105939607384414631737567918150080176199175105091593525647833281 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5268689739857529739376542698864105939607384414631737567918150080176199175105091593525647833281 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (789357264848867698930035839432717789840725408312941061607714584931683324830139742401 : Int) * 5268689739857529739376542698864105939607384414631737567918150080176199175105091593525647833281 = (789357264848867698930035839432717789840725408312941061607714584931683324830139742401 : Int) * 5268689739857529739376542698864105939607384414631737567918150080176199175105091593525647833281 := by decide +kernel
  have hBridge19 : (q11EdgeS005G027082F02LogP3 * (q11EdgeS005G027082F02LogY ^ 2)) = q11EdgeS005G027082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082F02LogY ^ 2) 3 q11EdgeS005G027082F02LogP3 q11EdgeS005G027082F02LogP4 q11EdgeS005G027082F02LogP3_exact hBridge19
theorem q11EdgeS005G027082F02LogP5_exact : (q11EdgeS005G027082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G027082F02LogP5 := by
  have hBridge1 : q11EdgeS005G027082F02LogP5 = N3.frac (744032682644162019096049091909727574734088868894523432063984695276619906909256621933386487347555003078001) (1419476741836559336071977294939950940288558275857744738463341726821306772291651064239163350120659776288465291871327601) := by simp only [q11EdgeS005G027082F02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G027082F02LogP4 = N3.frac (789357264848867698930035839432717789840725408312941061607714584931683324830139742401) (5268689739857529739376542698864105939607384414631737567918150080176199175105091593525647833281) := by simp only [q11EdgeS005G027082F02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G027082F02LogY = N3.frac (-30701472199) (519054341689) := by simp only [q11EdgeS005G027082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (519054341689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (519054341689 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (269417409626201163372721 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-30701472199 : Int) * (-30701472199 : Int) * (269417409626201163372721 : Int) = (942580395185969895601 : Int) * 519054341689 * 519054341689 := by decide +kernel
  have hBridge8 : (q11EdgeS005G027082F02LogY * q11EdgeS005G027082F02LogY) = N3.frac (942580395185969895601) (269417409626201163372721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082F02LogY ^ 2) = (q11EdgeS005G027082F02LogY * q11EdgeS005G027082F02LogY) := pow_two q11EdgeS005G027082F02LogY
  have hBridge10 : (q11EdgeS005G027082F02LogY ^ 2) = N3.frac (942580395185969895601) (269417409626201163372721) := hBridge9.trans hBridge8
  have hInt11 : (5268689739857529739376542698864105939607384414631737567918150080176199175105091593525647833281 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (269417409626201163372721 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1419476741836559336071977294939950940288558275857744738463341726821306772291651064239163350120659776288465291871327601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (789357264848867698930035839432717789840725408312941061607714584931683324830139742401 : Int) * (942580395185969895601 : Int) * (1419476741836559336071977294939950940288558275857744738463341726821306772291651064239163350120659776288465291871327601 : Int) = (744032682644162019096049091909727574734088868894523432063984695276619906909256621933386487347555003078001 : Int) * 5268689739857529739376542698864105939607384414631737567918150080176199175105091593525647833281 * 269417409626201163372721 := by decide +kernel
  have hBridge15 : (q11EdgeS005G027082F02LogP4 * (q11EdgeS005G027082F02LogY ^ 2)) = N3.frac (744032682644162019096049091909727574734088868894523432063984695276619906909256621933386487347555003078001) (1419476741836559336071977294939950940288558275857744738463341726821306772291651064239163350120659776288465291871327601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1419476741836559336071977294939950940288558275857744738463341726821306772291651064239163350120659776288465291871327601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1419476741836559336071977294939950940288558275857744738463341726821306772291651064239163350120659776288465291871327601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (744032682644162019096049091909727574734088868894523432063984695276619906909256621933386487347555003078001 : Int) * 1419476741836559336071977294939950940288558275857744738463341726821306772291651064239163350120659776288465291871327601 = (744032682644162019096049091909727574734088868894523432063984695276619906909256621933386487347555003078001 : Int) * 1419476741836559336071977294939950940288558275857744738463341726821306772291651064239163350120659776288465291871327601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G027082F02LogP4 * (q11EdgeS005G027082F02LogY ^ 2)) = q11EdgeS005G027082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082F02LogY ^ 2) 4 q11EdgeS005G027082F02LogP4 q11EdgeS005G027082F02LogP5 q11EdgeS005G027082F02LogP4_exact hBridge19
theorem q11EdgeS005G027082F02LogP6_exact : (q11EdgeS005G027082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G027082F02LogP6 := by
  have hBridge1 : q11EdgeS005G027082F02LogP6 = N3.frac (701310620038011560718618271315083939749272396797352542215797058289378475852045137762409891493190708913897309715416079629773601) (382431746810245704917845363170394659020731826346053042370862476440632175451695407810780299209336270604976500781881065384578671151773057772321) := by simp only [q11EdgeS005G027082F02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G027082F02LogP5 = N3.frac (744032682644162019096049091909727574734088868894523432063984695276619906909256621933386487347555003078001) (1419476741836559336071977294939950940288558275857744738463341726821306772291651064239163350120659776288465291871327601) := by simp only [q11EdgeS005G027082F02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G027082F02LogY = N3.frac (-30701472199) (519054341689) := by simp only [q11EdgeS005G027082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (519054341689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (519054341689 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (269417409626201163372721 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-30701472199 : Int) * (-30701472199 : Int) * (269417409626201163372721 : Int) = (942580395185969895601 : Int) * 519054341689 * 519054341689 := by decide +kernel
  have hBridge8 : (q11EdgeS005G027082F02LogY * q11EdgeS005G027082F02LogY) = N3.frac (942580395185969895601) (269417409626201163372721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082F02LogY ^ 2) = (q11EdgeS005G027082F02LogY * q11EdgeS005G027082F02LogY) := pow_two q11EdgeS005G027082F02LogY
  have hBridge10 : (q11EdgeS005G027082F02LogY ^ 2) = N3.frac (942580395185969895601) (269417409626201163372721) := hBridge9.trans hBridge8
  have hInt11 : (1419476741836559336071977294939950940288558275857744738463341726821306772291651064239163350120659776288465291871327601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (269417409626201163372721 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (382431746810245704917845363170394659020731826346053042370862476440632175451695407810780299209336270604976500781881065384578671151773057772321 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (744032682644162019096049091909727574734088868894523432063984695276619906909256621933386487347555003078001 : Int) * (942580395185969895601 : Int) * (382431746810245704917845363170394659020731826346053042370862476440632175451695407810780299209336270604976500781881065384578671151773057772321 : Int) = (701310620038011560718618271315083939749272396797352542215797058289378475852045137762409891493190708913897309715416079629773601 : Int) * 1419476741836559336071977294939950940288558275857744738463341726821306772291651064239163350120659776288465291871327601 * 269417409626201163372721 := by decide +kernel
  have hBridge15 : (q11EdgeS005G027082F02LogP5 * (q11EdgeS005G027082F02LogY ^ 2)) = N3.frac (701310620038011560718618271315083939749272396797352542215797058289378475852045137762409891493190708913897309715416079629773601) (382431746810245704917845363170394659020731826346053042370862476440632175451695407810780299209336270604976500781881065384578671151773057772321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (382431746810245704917845363170394659020731826346053042370862476440632175451695407810780299209336270604976500781881065384578671151773057772321 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (382431746810245704917845363170394659020731826346053042370862476440632175451695407810780299209336270604976500781881065384578671151773057772321 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (701310620038011560718618271315083939749272396797352542215797058289378475852045137762409891493190708913897309715416079629773601 : Int) * 382431746810245704917845363170394659020731826346053042370862476440632175451695407810780299209336270604976500781881065384578671151773057772321 = (701310620038011560718618271315083939749272396797352542215797058289378475852045137762409891493190708913897309715416079629773601 : Int) * 382431746810245704917845363170394659020731826346053042370862476440632175451695407810780299209336270604976500781881065384578671151773057772321 := by decide +kernel
  have hBridge19 : (q11EdgeS005G027082F02LogP5 * (q11EdgeS005G027082F02LogY ^ 2)) = q11EdgeS005G027082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082F02LogY ^ 2) 5 q11EdgeS005G027082F02LogP5 q11EdgeS005G027082F02LogP6 q11EdgeS005G027082F02LogP5_exact hBridge19
def q11EdgeS005G027082F02LogPositive : QI := ⟨((1078074215677 : Rat) / 549755813888), ((539037107839 : Rat) / 274877906944)⟩
theorem q11EdgeS005G027082F02LogPositive_exact : logPos q11EdgeS005G027082F02LogArgument q11EdgeS005G027082F02LogK = q11EdgeS005G027082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G027082F02LogArgument q11EdgeS005G027082F02LogK q11EdgeS005G027082F02LogDown q11EdgeS005G027082F02LogUp q11EdgeS005G027082F02LogY q11EdgeS005G027082F02LogH0 q11EdgeS005G027082F02LogP6 q11EdgeS005G027082F02LogPositive
    q11EdgeS005G027082F02LogDown_exact q11EdgeS005G027082F02LogUp_exact q11EdgeS005G027082F02LogY_exact q11EdgeS005G027082F02LogH0_exact q11EdgeS005G027082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G027082F02LogDown = N3.frac (244176434745) (274877906944) := by simp only [q11EdgeS005G027082F02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G027082F02LogUp = N3.frac (976705738981) (1099511627776) := by simp only [q11EdgeS005G027082F02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G027082F02LogY = N3.frac (-30701472199) (519054341689) := by simp only [q11EdgeS005G027082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G027082F02LogH0 = N3.frac (4924234900227955065861030333951028762291949664455911376088349884331115594973837294701533045472689278813446444880498594988) (4918486910463678099489401326966930008099854425847085518775479083435827965990570937588701008168086124839532236334150137465) := by simp only [q11EdgeS005G027082F02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G027082F02LogP6 = N3.frac (701310620038011560718618271315083939749272396797352542215797058289378475852045137762409891493190708913897309715416079629773601) (382431746810245704917845363170394659020731826346053042370862476440632175451695407810780299209336270604976500781881065384578671151773057772321) := by simp only [q11EdgeS005G027082F02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 274877906944 < (244176434745 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G027082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (519054341689 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-30701472199 : Int) * 1 < (0 : Int) * 519054341689 := by decide +kernel
  have hBridge16 : q11EdgeS005G027082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G027082F02LogY) = N3.frac (30701472199) (519054341689) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-30701472199) (519054341689))
  have hInt18 : (519054341689 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4918486910463678099489401326966930008099854425847085518775479083435827965990570937588701008168086124839532236334150137465 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2552961985416687921676077852801542898427609376784792040127291345048372789163891678791358706839336555387638475693116266231184430278385 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-30701472199 : Int) * (4924234900227955065861030333951028762291949664455911376088349884331115594973837294701533045472689278813446444880498594988 : Int) * (2552961985416687921676077852801542898427609376784792040127291345048372789163891678791358706839336555387638475693116266231184430278385 : Int) = (-151181260890694101217153636795293195372955672144800541574184307341576611149744609835628486798259572707256385734874013491282642738612 : Int) * 519054341689 * 4918486910463678099489401326966930008099854425847085518775479083435827965990570937588701008168086124839532236334150137465 := by decide +kernel
  have hBridge22 : (q11EdgeS005G027082F02LogY * q11EdgeS005G027082F02LogH0) = N3.frac (-151181260890694101217153636795293195372955672144800541574184307341576611149744609835628486798259572707256385734874013491282642738612) (2552961985416687921676077852801542898427609376784792040127291345048372789163891678791358706839336555387638475693116266231184430278385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2552961985416687921676077852801542898427609376784792040127291345048372789163891678791358706839336555387638475693116266231184430278385 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2552961985416687921676077852801542898427609376784792040127291345048372789163891678791358706839336555387638475693116266231184430278385 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-151181260890694101217153636795293195372955672144800541574184307341576611149744609835628486798259572707256385734874013491282642738612 : Int) * (2552961985416687921676077852801542898427609376784792040127291345048372789163891678791358706839336555387638475693116266231184430278385 : Int) = (-302362521781388202434307273590586390745911344289601083148368614683153222299489219671256973596519145414512771469748026982565285477224 : Int) * 1 * 2552961985416687921676077852801542898427609376784792040127291345048372789163891678791358706839336555387638475693116266231184430278385 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G027082F02LogY * q11EdgeS005G027082F02LogH0)) = N3.frac (-302362521781388202434307273590586390745911344289601083148368614683153222299489219671256973596519145414512771469748026982565285477224) (2552961985416687921676077852801542898427609376784792040127291345048372789163891678791358706839336555387638475693116266231184430278385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (519054341689 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (382431746810245704917845363170394659020731826346053042370862476440632175451695407810780299209336270604976500781881065384578671151773057772321 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (198502858581566409966471974808710325672327583527061228211283646504044605720071706120168956883512485141496439380654070172286447767313979907138641500590169 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (30701472199 : Int) * (701310620038011560718618271315083939749272396797352542215797058289378475852045137762409891493190708913897309715416079629773601 : Int) * (198502858581566409966471974808710325672327583527061228211283646504044605720071706120168956883512485141496439380654070172286447767313979907138641500590169 : Int) = (21531268503960464254643259318473488745563677520752015711640267243697335773360556634305752350920801147525119738968739370471064423765618599 : Int) * 519054341689 * 382431746810245704917845363170394659020731826346053042370862476440632175451695407810780299209336270604976500781881065384578671151773057772321 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G027082F02LogY) * q11EdgeS005G027082F02LogP6) = N3.frac (21531268503960464254643259318473488745563677520752015711640267243697335773360556634305752350920801147525119738968739370471064423765618599) (198502858581566409966471974808710325672327583527061228211283646504044605720071706120168956883512485141496439380654070172286447767313979907138641500590169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (519054341689 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (519054341689 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (269417409626201163372721 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-30701472199 : Int) * (-30701472199 : Int) * (269417409626201163372721 : Int) = (942580395185969895601 : Int) * 519054341689 * 519054341689 := by decide +kernel
  have hBridge37 : (q11EdgeS005G027082F02LogY * q11EdgeS005G027082F02LogY) = N3.frac (942580395185969895601) (269417409626201163372721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G027082F02LogY ^ 2) = (q11EdgeS005G027082F02LogY * q11EdgeS005G027082F02LogY) := pow_two q11EdgeS005G027082F02LogY
  have hBridge39 : (q11EdgeS005G027082F02LogY ^ 2) = N3.frac (942580395185969895601) (269417409626201163372721) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (269417409626201163372721 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (269417409626201163372721 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 269417409626201163372721 - (942580395185969895601 : Int) * 1) * (269417409626201163372721 : Int) = (268474829231015193477120 : Int) * 1 * 269417409626201163372721 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G027082F02LogY ^ 2)) = N3.frac (268474829231015193477120) (269417409626201163372721) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (198502858581566409966471974808710325672327583527061228211283646504044605720071706120168956883512485141496439380654070172286447767313979907138641500590169 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (269417409626201163372721 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (197808378951809174752992485728819495073472174550591439301028894822935588492970144938573542703984920161269289759753187773898079920342834630517711364423680 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (268474829231015193477120 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (21531268503960464254643259318473488745563677520752015711640267243697335773360556634305752350920801147525119738968739370471064423765618599 : Int) * 269417409626201163372721 * (197808378951809174752992485728819495073472174550591439301028894822935588492970144938573542703984920161269289759753187773898079920342834630517711364423680 : Int) = (21531268503960464254643259318473488745563677520752015711640267243697335773360556634305752350920801147525119738968739370471064423765618599 : Int) * 198502858581566409966471974808710325672327583527061228211283646504044605720071706120168956883512485141496439380654070172286447767313979907138641500590169 * (268474829231015193477120 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G027082F02LogY) * q11EdgeS005G027082F02LogP6) / ((1 : Rat) - (q11EdgeS005G027082F02LogY ^ 2))) = N3.frac (21531268503960464254643259318473488745563677520752015711640267243697335773360556634305752350920801147525119738968739370471064423765618599) (197808378951809174752992485728819495073472174550591439301028894822935588492970144938573542703984920161269289759753187773898079920342834630517711364423680) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (197808378951809174752992485728819495073472174550591439301028894822935588492970144938573542703984920161269289759753187773898079920342834630517711364423680 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (98904189475904587376496242864409747536736087275295719650514447411467794246485072469286771351992460080634644879876593886949039960171417315258855682211840 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (21531268503960464254643259318473488745563677520752015711640267243697335773360556634305752350920801147525119738968739370471064423765618599 : Int) * (98904189475904587376496242864409747536736087275295719650514447411467794246485072469286771351992460080634644879876593886949039960171417315258855682211840 : Int) = (21531268503960464254643259318473488745563677520752015711640267243697335773360556634305752350920801147525119738968739370471064423765618599 : Int) * 1 * 197808378951809174752992485728819495073472174550591439301028894822935588492970144938573542703984920161269289759753187773898079920342834630517711364423680 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G027082F02LogY) * q11EdgeS005G027082F02LogP6) / ((1 : Rat) - (q11EdgeS005G027082F02LogY ^ 2)))) = N3.frac (21531268503960464254643259318473488745563677520752015711640267243697335773360556634305752350920801147525119738968739370471064423765618599) (98904189475904587376496242864409747536736087275295719650514447411467794246485072469286771351992460080634644879876593886949039960171417315258855682211840) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS005G027082F02LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS005G027082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS005G027082F02LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G027082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((976705738981 : Int) * 274877906944 - (244176434745 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge71 : (q11EdgeS005G027082F02LogUp - q11EdgeS005G027082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (976705738980 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (244176434745 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 274877906944 * (976705738980 : Int) = (1 : Int) * 1099511627776 * (244176434745 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G027082F02LogUp - q11EdgeS005G027082F02LogDown) / q11EdgeS005G027082F02LogDown) = N3.frac (1) (976705738980) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (2552961985416687921676077852801542898427609376784792040127291345048372789163891678791358706839336555387638475693116266231184430278385 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (98904189475904587376496242864409747536736087275295719650514447411467794246485072469286771351992460080634644879876593886949039960171417315258855682211840 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (4569373553786791936794126420335730336197207232118662247853767470409812094187610348081048836462051655725320593450298637577045646159919479964959132518187008 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-302362521781388202434307273590586390745911344289601083148368614683153222299489219671256973596519145414512771469748026982565285477224 : Int) * 98904189475904587376496242864409747536736087275295719650514447411467794246485072469286771351992460080634644879876593886949039960171417315258855682211840 - (21531268503960464254643259318473488745563677520752015711640267243697335773360556634305752350920801147525119738968739370471064423765618599 : Int) * 2552961985416687921676077852801542898427609376784792040127291345048372789163891678791358706839336555387638475693116266231184430278385) * (4569373553786791936794126420335730336197207232118662247853767470409812094187610348081048836462051655725320593450298637577045646159919479964959132518187008 : Int) = (-541178176007449724749440448282177904788750746969789906315994179809861494350848418645570219315650607311980960455390534190216397943936265684766701112413373 : Int) * 2552961985416687921676077852801542898427609376784792040127291345048372789163891678791358706839336555387638475693116266231184430278385 * 98904189475904587376496242864409747536736087275295719650514447411467794246485072469286771351992460080634644879876593886949039960171417315258855682211840 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G027082F02LogY * q11EdgeS005G027082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G027082F02LogY) * q11EdgeS005G027082F02LogP6) / ((1 : Rat) - (q11EdgeS005G027082F02LogY ^ 2))))) = N3.frac (-541178176007449724749440448282177904788750746969789906315994179809861494350848418645570219315650607311980960455390534190216397943936265684766701112413373) (4569373553786791936794126420335730336197207232118662247853767470409812094187610348081048836462051655725320593450298637577045646159919479964959132518187008) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G027082F02LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (4569373553786791936794126420335730336197207232118662247853767470409812094187610348081048836462051655725320593450298637577045646159919479964959132518187008 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (2178847100156208008191168985526909988497356048640566944052585349278360411733441518822216432791734531271610542988919562138102362709007015211562696704000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-541178176007449724749440448282177904788750746969789906315994179809861494350848418645570219315650607311980960455390534190216397943936265684766701112413373 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 4569373553786791936794126420335730336197207232118662247853767470409812094187610348081048836462051655725320593450298637577045646159919479964959132518187008) * (2178847100156208008191168985526909988497356048640566944052585349278360411733441518822216432791734531271610542988919562138102362709007015211562696704000000000000000000000 : Int) = (4272731309504522131542361625415517796958543289114968536978134709436801104097669585755421013261999191288434767348226440418265281603116458204657314618408116460075717794079 : Int) * 4569373553786791936794126420335730336197207232118662247853767470409812094187610348081048836462051655725320593450298637577045646159919479964959132518187008 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G027082F02LogY * q11EdgeS005G027082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G027082F02LogY) * q11EdgeS005G027082F02LogP6) / ((1 : Rat) - (q11EdgeS005G027082F02LogY ^ 2))))) + ((q11EdgeS005G027082F02LogK : Rat) * L2.lo)) = N3.frac (4272731309504522131542361625415517796958543289114968536978134709436801104097669585755421013261999191288434767348226440418265281603116458204657314618408116460075717794079) (2178847100156208008191168985526909988497356048640566944052585349278360411733441518822216432791734531271610542988919562138102362709007015211562696704000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (2552961985416687921676077852801542898427609376784792040127291345048372789163891678791358706839336555387638475693116266231184430278385 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (98904189475904587376496242864409747536736087275295719650514447411467794246485072469286771351992460080634644879876593886949039960171417315258855682211840 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (22846867768933959683970632101678651680986036160593311239268837352049060470938051740405244182310258278626602967251493187885228230799597399824795662590935040 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-302362521781388202434307273590586390745911344289601083148368614683153222299489219671256973596519145414512771469748026982565285477224 : Int) * 98904189475904587376496242864409747536736087275295719650514447411467794246485072469286771351992460080634644879876593886949039960171417315258855682211840 + (21531268503960464254643259318473488745563677520752015711640267243697335773360556634305752350920801147525119738968739370471064423765618599 : Int) * 2552961985416687921676077852801542898427609376784792040127291345048372789163891678791358706839336555387638475693116266231184430278385) * (22846867768933959683970632101678651680986036160593311239268837352049060470938051740405244182310258278626602967251493187885228230799597399824795662590935040 : Int) = (-2705890880037238676301153411676403878757948600097149081160956311618048693950775505058723804001087987302318676866822514345762586162092170792069725846274127 : Int) * 2552961985416687921676077852801542898427609376784792040127291345048372789163891678791358706839336555387638475693116266231184430278385 * 98904189475904587376496242864409747536736087275295719650514447411467794246485072469286771351992460080634644879876593886949039960171417315258855682211840 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G027082F02LogY * q11EdgeS005G027082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G027082F02LogY) * q11EdgeS005G027082F02LogP6) / ((1 : Rat) - (q11EdgeS005G027082F02LogY ^ 2))))) = N3.frac (-2705890880037238676301153411676403878757948600097149081160956311618048693950775505058723804001087987302318676866822514345762586162092170792069725846274127) (22846867768933959683970632101678651680986036160593311239268837352049060470938051740405244182310258278626602967251493187885228230799597399824795662590935040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (22846867768933959683970632101678651680986036160593311239268837352049060470938051740405244182310258278626602967251493187885228230799597399824795662590935040 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (976705738980 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (22846867768933959683970632101678651680986036160593311239268837352049060470938051740405244182310258278626602967251493187885228230799597399824795662590935040 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-2705890880037238676301153411676403878757948600097149081160956311618048693950775505058723804001087987302318676866822514345762586162092170792069725846274127 : Int) * 976705738980 + (1 : Int) * 22846867768933959683970632101678651680986036160593311239268837352049060470938051740405244182310258278626602967251493187885228230799597399824795662590935040) * (22846867768933959683970632101678651680986036160593311239268837352049060470938051740405244182310258278626602967251493187885228230799597399824795662590935040 : Int) = (-2705890880013846914732522150756431689140172538812695466021215248274031977142142731368110005719497752735321765865804487986779705531076562678170940244787279 : Int) * 22846867768933959683970632101678651680986036160593311239268837352049060470938051740405244182310258278626602967251493187885228230799597399824795662590935040 * 976705738980 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G027082F02LogY * q11EdgeS005G027082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G027082F02LogY) * q11EdgeS005G027082F02LogP6) / ((1 : Rat) - (q11EdgeS005G027082F02LogY ^ 2))))) + ((q11EdgeS005G027082F02LogUp - q11EdgeS005G027082F02LogDown) / q11EdgeS005G027082F02LogDown)) = N3.frac (-2705890880013846914732522150756431689140172538812695466021215248274031977142142731368110005719497752735321765865804487986779705531076562678170940244787279) (22846867768933959683970632101678651680986036160593311239268837352049060470938051740405244182310258278626602967251493187885228230799597399824795662590935040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G027082F02LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (22846867768933959683970632101678651680986036160593311239268837352049060470938051740405244182310258278626602967251493187885228230799597399824795662590935040 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (2178847100156208008191168985526909988497356048640566944052585349278360411733441518822216432791734531271610542988919562138102362709007015211562696704000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-2705890880013846914732522150756431689140172538812695466021215248274031977142142731368110005719497752735321765865804487986779705531076562678170940244787279 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 22846867768933959683970632101678651680986036160593311239268837352049060470938051740405244182310258278626602967251493187885228230799597399824795662590935040) * (2178847100156208008191168985526909988497356048640566944052585349278360411733441518822216432791734531271610542988919562138102362709007015211562696704000000000000000000000 : Int) = (4272731309506753892433629468086078606461668774758478403749996144302471825946148463196435138348933227452317859175435813682595391494088523682917188009528872437656206665441 : Int) * 22846867768933959683970632101678651680986036160593311239268837352049060470938051740405244182310258278626602967251493187885228230799597399824795662590935040 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G027082F02LogY * q11EdgeS005G027082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G027082F02LogY) * q11EdgeS005G027082F02LogP6) / ((1 : Rat) - (q11EdgeS005G027082F02LogY ^ 2))))) + ((q11EdgeS005G027082F02LogUp - q11EdgeS005G027082F02LogDown) / q11EdgeS005G027082F02LogDown)) + ((q11EdgeS005G027082F02LogK : Rat) * L2.hi)) = N3.frac (4272731309506753892433629468086078606461668774758478403749996144302471825946148463196435138348933227452317859175435813682595391494088523682917188009528872437656206665441) (2178847100156208008191168985526909988497356048640566944052585349278360411733441518822216432791734531271610542988919562138102362709007015211562696704000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2178847100156208008191168985526909988497356048640566944052585349278360411733441518822216432791734531271610542988919562138102362709007015211562696704000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (2156148431354 : Int) * 2178847100156208008191168985526909988497356048640566944052585349278360411733441518822216432791734531271610542988919562138102362709007015211562696704000000000000000000000 ≤ (4272731309504522131542361625415517796958543289114968536978134709436801104097669585755421013261999191288434767348226440418265281603116458204657314618408116460075717794079 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (4272731309504522131542361625415517796958543289114968536978134709436801104097669585755421013261999191288434767348226440418265281603116458204657314618408116460075717794079 : Int) * 1099511627776 < ((2156148431354 : Int)+1) * 2178847100156208008191168985526909988497356048640566944052585349278360411733441518822216432791734531271610542988919562138102362709007015211562696704000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G027082F02LogY * q11EdgeS005G027082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G027082F02LogY) * q11EdgeS005G027082F02LogP6) / ((1 : Rat) - (q11EdgeS005G027082F02LogY ^ 2))))) + ((q11EdgeS005G027082F02LogK : Rat) * L2.lo))) = N3.frac (2156148431354) 1099511627776 := root129_rdn_cert (2156148431354 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2178847100156208008191168985526909988497356048640566944052585349278360411733441518822216432791734531271610542988919562138102362709007015211562696704000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((2156148431356 : Int)-1) * 2178847100156208008191168985526909988497356048640566944052585349278360411733441518822216432791734531271610542988919562138102362709007015211562696704000000000000000000000 < (4272731309506753892433629468086078606461668774758478403749996144302471825946148463196435138348933227452317859175435813682595391494088523682917188009528872437656206665441 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (4272731309506753892433629468086078606461668774758478403749996144302471825946148463196435138348933227452317859175435813682595391494088523682917188009528872437656206665441 : Int) * 1099511627776 ≤ (2156148431356 : Int) * 2178847100156208008191168985526909988497356048640566944052585349278360411733441518822216432791734531271610542988919562138102362709007015211562696704000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G027082F02LogY * q11EdgeS005G027082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G027082F02LogY) * q11EdgeS005G027082F02LogP6) / ((1 : Rat) - (q11EdgeS005G027082F02LogY ^ 2))))) + ((q11EdgeS005G027082F02LogUp - q11EdgeS005G027082F02LogDown) / q11EdgeS005G027082F02LogDown)) + ((q11EdgeS005G027082F02LogK : Rat) * L2.hi))) = N3.frac (2156148431356) 1099511627776 := root129_rup_cert (2156148431356 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G027082F02LogPositive.lo = N3.frac (1078074215677) (549755813888) := by simp only [q11EdgeS005G027082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G027082F02LogPositive.hi = N3.frac (539037107839) (274877906944) := by simp only [q11EdgeS005G027082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (2156148431354 : Int) * 549755813888 = (1078074215677 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G027082F02LogY * q11EdgeS005G027082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G027082F02LogY) * q11EdgeS005G027082F02LogP6) / ((1 : Rat) - (q11EdgeS005G027082F02LogY ^ 2))))) + ((q11EdgeS005G027082F02LogK : Rat) * L2.lo))) = q11EdgeS005G027082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (2156148431356 : Int) * 274877906944 = (539037107839 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G027082F02LogY * q11EdgeS005G027082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G027082F02LogY) * q11EdgeS005G027082F02LogP6) / ((1 : Rat) - (q11EdgeS005G027082F02LogY ^ 2))))) + ((q11EdgeS005G027082F02LogUp - q11EdgeS005G027082F02LogDown) / q11EdgeS005G027082F02LogDown)) + ((q11EdgeS005G027082F02LogK : Rat) * L2.hi))) = q11EdgeS005G027082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G027082F02LogValue : QI := ⟨((1078074215677 : Rat) / 549755813888), ((539037107839 : Rat) / 274877906944)⟩
theorem q11EdgeS005G027082F02LogValue_exact : logI q11EdgeS005G027082F02LogArgument = q11EdgeS005G027082F02LogValue := by
  refine q11LogI082_exact q11EdgeS005G027082F02LogArgument q11EdgeS005G027082F02LogK q11EdgeS005G027082F02LogPositive q11EdgeS005G027082F02LogValue q11EdgeS005G027082F02LogK_exact q11EdgeS005G027082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G027082F02LogArgument = N3.frac (1334786890522997179313122891489607535765395321) (187827004613660638359783856482271908025000000) := by simp only [q11EdgeS005G027082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (187827004613660638359783856482271908025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 187827004613660638359783856482271908025000000 < (1334786890522997179313122891489607535765395321 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G027082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G027082F02LogPositive.lo = N3.frac (1078074215677) (549755813888) := by simp only [q11EdgeS005G027082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G027082F02LogPositive.hi = N3.frac (539037107839) (274877906944) := by simp only [q11EdgeS005G027082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G027082F02LogValue.lo = N3.frac (1078074215677) (549755813888) := by simp only [q11EdgeS005G027082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G027082F02LogValue.hi = N3.frac (539037107839) (274877906944) := by simp only [q11EdgeS005G027082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1078074215677 : Int) * 549755813888 = (1078074215677 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G027082F02LogPositive.lo = q11EdgeS005G027082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (539037107839 : Int) * 274877906944 = (539037107839 : Int) * 274877906944 := by decide +kernel
  have hBridge20 : q11EdgeS005G027082F02LogPositive.hi = q11EdgeS005G027082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G027082F02AtanMagnitude : Rat := ((35399757252323183807861 : Rat) / 9035711206075000000000)
def q11EdgeS005G027082F02AtanReduced : Rat := ((9035711206075000000000 : Rat) / 35399757252323183807861)
def q11EdgeS005G027082F02AtanRatio : Rat := ((743087571976816192139 : Rat) / 150634740215367735231444)
def q11EdgeS005G027082F02AtanDown : Rat := ((5423937563 : Rat) / 1099511627776)
def q11EdgeS005G027082F02AtanUp : Rat := ((1355984391 : Rat) / 274877906944)
def q11EdgeS005G027082F02AtanIndex : Nat := 1
theorem q11EdgeS005G027082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G027082F02AtanArgument = q11EdgeS005G027082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS005G027082F02AtanArgument = N3.frac (35399757252323183807861) (9035711206075000000000) := by simp only [q11EdgeS005G027082F02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (9035711206075000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 9035711206075000000000 ≤ (35399757252323183807861 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G027082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G027082F02AtanMagnitude = N3.frac (35399757252323183807861) (9035711206075000000000) := by simp only [q11EdgeS005G027082F02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (9035711206075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (9035711206075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (35399757252323183807861 : Int) * 9035711206075000000000 = (35399757252323183807861 : Int) * 9035711206075000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G027082F02AtanArgument = q11EdgeS005G027082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G027082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS005G027082F02AtanMagnitude = q11EdgeS005G027082F02AtanReduced := by
  have hBridge1 : q11EdgeS005G027082F02AtanMagnitude = N3.frac (35399757252323183807861) (9035711206075000000000) := by simp only [q11EdgeS005G027082F02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (9035711206075000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 9035711206075000000000 < (35399757252323183807861 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G027082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (9035711206075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (35399757252323183807861 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (35399757252323183807861 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 9035711206075000000000 * (35399757252323183807861 : Int) = (9035711206075000000000 : Int) * 1 * (35399757252323183807861 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G027082F02AtanMagnitude) = N3.frac (9035711206075000000000) (35399757252323183807861) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G027082F02AtanReduced = N3.frac (9035711206075000000000) (35399757252323183807861) := by simp only [q11EdgeS005G027082F02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (35399757252323183807861 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (35399757252323183807861 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9035711206075000000000 : Int) * 35399757252323183807861 = (9035711206075000000000 : Int) * 35399757252323183807861 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G027082F02AtanMagnitude) = q11EdgeS005G027082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G027082F02AtanIndex_exact : atIdx q11EdgeS005G027082F02AtanReduced = q11EdgeS005G027082F02AtanIndex := by
  have hBridge1 : q11EdgeS005G027082F02AtanReduced = N3.frac (9035711206075000000000) (35399757252323183807861) := by simp only [q11EdgeS005G027082F02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (35399757252323183807861 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 35399757252323183807861 ≤ (9035711206075000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G027082F02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (35399757252323183807861 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (9035711206075000000000 : Int) * 8 < (3 : Int) * 35399757252323183807861 := by decide +kernel
  have hBridge25 : q11EdgeS005G027082F02AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G027082F02AtanIndex]
theorem q11EdgeS005G027082F02AtanRatio_exact : (q11EdgeS005G027082F02AtanReduced - (q11EdgeS005G027082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS005G027082F02AtanReduced * ((q11EdgeS005G027082F02AtanIndex : Rat) / 4)) = q11EdgeS005G027082F02AtanRatio := by
  have hBridge1 : q11EdgeS005G027082F02AtanReduced = N3.frac (9035711206075000000000) (35399757252323183807861) := by simp only [q11EdgeS005G027082F02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G027082F02AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G027082F02AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G027082F02AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G027082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (35399757252323183807861 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (141599029009292735231444 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((9035711206075000000000 : Int) * 4 - (1 : Int) * 35399757252323183807861) * (141599029009292735231444 : Int) = (743087571976816192139 : Int) * 35399757252323183807861 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G027082F02AtanReduced - ((q11EdgeS005G027082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (743087571976816192139) (141599029009292735231444) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (35399757252323183807861 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (35399757252323183807861 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9035711206075000000000 : Int) * (1 : Int) * (35399757252323183807861 : Int) = (2258927801518750000000 : Int) * 35399757252323183807861 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G027082F02AtanReduced * ((q11EdgeS005G027082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (2258927801518750000000) (35399757252323183807861) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (35399757252323183807861 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (35399757252323183807861 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 35399757252323183807861 + (2258927801518750000000 : Int) * 1) * (35399757252323183807861 : Int) = (37658685053841933807861 : Int) * 1 * 35399757252323183807861 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G027082F02AtanReduced * ((q11EdgeS005G027082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (37658685053841933807861) (35399757252323183807861) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (141599029009292735231444 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (35399757252323183807861 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (150634740215367735231444 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (37658685053841933807861 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (743087571976816192139 : Int) * 35399757252323183807861 * (150634740215367735231444 : Int) = (743087571976816192139 : Int) * 141599029009292735231444 * (37658685053841933807861 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G027082F02AtanReduced - ((q11EdgeS005G027082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G027082F02AtanReduced * ((q11EdgeS005G027082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (743087571976816192139) (150634740215367735231444) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G027082F02AtanRatio = N3.frac (743087571976816192139) (150634740215367735231444) := by simp only [q11EdgeS005G027082F02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (150634740215367735231444 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (150634740215367735231444 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (743087571976816192139 : Int) * 150634740215367735231444 = (743087571976816192139 : Int) * 150634740215367735231444 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G027082F02AtanReduced - ((q11EdgeS005G027082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G027082F02AtanReduced * ((q11EdgeS005G027082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G027082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G027082F02AtanDown_exact : rdn q11EdgeS005G027082F02AtanRatio = q11EdgeS005G027082F02AtanDown := by
  have hBridge1 : q11EdgeS005G027082F02AtanRatio = N3.frac (743087571976816192139) (150634740215367735231444) := by simp only [q11EdgeS005G027082F02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (150634740215367735231444 : Nat) := by decide +kernel
  have hInt3 : (5423937563 : Int) * 150634740215367735231444 ≤ (743087571976816192139 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (743087571976816192139 : Int) * 1099511627776 < ((5423937563 : Int)+1) * 150634740215367735231444 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G027082F02AtanRatio) = N3.frac (5423937563) 1099511627776 := root129_rdn_cert (5423937563 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G027082F02AtanDown = N3.frac (5423937563) (1099511627776) := by simp only [q11EdgeS005G027082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (5423937563 : Int) * 1099511627776 = (5423937563 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G027082F02AtanRatio) = q11EdgeS005G027082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G027082F02AtanUp_exact : rup q11EdgeS005G027082F02AtanRatio = q11EdgeS005G027082F02AtanUp := by
  have hBridge1 : q11EdgeS005G027082F02AtanRatio = N3.frac (743087571976816192139) (150634740215367735231444) := by simp only [q11EdgeS005G027082F02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (150634740215367735231444 : Nat) := by decide +kernel
  have hInt3 : ((5423937564 : Int)-1) * 150634740215367735231444 < (743087571976816192139 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (743087571976816192139 : Int) * 1099511627776 ≤ (5423937564 : Int) * 150634740215367735231444 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G027082F02AtanRatio) = N3.frac (5423937564) 1099511627776 := root129_rup_cert (5423937564 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G027082F02AtanUp = N3.frac (1355984391) (274877906944) := by simp only [q11EdgeS005G027082F02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (5423937564 : Int) * 274877906944 = (1355984391 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G027082F02AtanRatio) = q11EdgeS005G027082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G027082F02AtanH0 : Rat := ((813402113618305183477230666804239516540939389224355723593063106448342367107072525782973197936603613548901878136468038256183 : Rat) / (315 * 2 ^ 400))
def q11EdgeS005G027082F02AtanH1 : Rat := ((224275364148580882837773990618298018172217101208769128497230575819573289841030641969424282639575153 : Rat) / (315 * 2 ^ 320))
def q11EdgeS005G027082F02AtanH2 : Rat := ((111309430294917650816542725945536103457541904408358787405142453775528406183 : Rat) / (315 * 2 ^ 240))
def q11EdgeS005G027082F02AtanH3 : Rat := ((13153265782379035286772445565019481372575585261389 : Rat) / (63 * 2 ^ 160))
def q11EdgeS005G027082F02AtanH4 : Rat := ((1208901749442975910941565 : Rat) / (9 * 2 ^ 80))
def q11EdgeS005G027082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G027082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G027082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G027082F02AtanP1 : Rat := ((29419098687322378969 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G027082F02AtanP2 : Rat := ((865483367574413321376352555605653502961 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G027082F02AtanP3 : Rat := ((25461740602907774953423649898792549656593571459062805627209 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G027082F02AtanP4 : Rat := ((749061459547947040198868031783884319762263935507129198896960996358930035767521 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G027082F02AtanP5 : Rat := ((22036713001310794044906757105625458090331454955045462267043617899563408619212544707218793543665849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G027082F02AtanP6 : Rat := ((648300234529762383182955266436302214475888593142091366322368440194553496599211454190856662316763657002671115881129681 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G027082F02AtanH6_exact : hsum (-q11EdgeS005G027082F02AtanDown ^ 2) 6 0 = q11EdgeS005G027082F02AtanH6 := by
  have hBridge1 : q11EdgeS005G027082F02AtanDown = N3.frac (5423937563) (1099511627776) := by simp only [q11EdgeS005G027082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5423937563 : Int) * (5423937563 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (29419098687322378969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G027082F02AtanDown * q11EdgeS005G027082F02AtanDown) = N3.frac (29419098687322378969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082F02AtanDown ^ 2) = (q11EdgeS005G027082F02AtanDown * q11EdgeS005G027082F02AtanDown) := pow_two q11EdgeS005G027082F02AtanDown
  have hBridge8 : (q11EdgeS005G027082F02AtanDown ^ 2) = N3.frac (29419098687322378969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G027082F02AtanDown ^ 2)) = N3.frac (-29419098687322378969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (29419098687322378969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G027082F02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G027082F02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G027082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G027082F02AtanH5_exact : hsum (-q11EdgeS005G027082F02AtanDown ^ 2) 5 1 = q11EdgeS005G027082F02AtanH5 := by
  have hBridge1 : q11EdgeS005G027082F02AtanDown = N3.frac (5423937563) (1099511627776) := by simp only [q11EdgeS005G027082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5423937563 : Int) * (5423937563 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (29419098687322378969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G027082F02AtanDown * q11EdgeS005G027082F02AtanDown) = N3.frac (29419098687322378969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082F02AtanDown ^ 2) = (q11EdgeS005G027082F02AtanDown * q11EdgeS005G027082F02AtanDown) := pow_two q11EdgeS005G027082F02AtanDown
  have hBridge8 : (q11EdgeS005G027082F02AtanDown ^ 2) = N3.frac (29419098687322378969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G027082F02AtanDown ^ 2)) = N3.frac (-29419098687322378969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (29419098687322378969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G027082F02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G027082F02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G027082F02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G027082F02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-29419098687322378969 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G027082F02AtanDown ^ 2)) * q11EdgeS005G027082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G027082F02AtanDown ^ 2)) * q11EdgeS005G027082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G027082F02AtanDown ^ 2)) * q11EdgeS005G027082F02AtanH6)) = q11EdgeS005G027082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G027082F02AtanDown ^ 2) 5 0 q11EdgeS005G027082F02AtanH6 q11EdgeS005G027082F02AtanH5 q11EdgeS005G027082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_83e5f06319ad21fa : q11EdgeS005G027082F02AtanH4 = N3.frac (1208901749442975910941565) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G027082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082F02AtanH4_exact : hsum (-q11EdgeS005G027082F02AtanDown ^ 2) 4 2 = q11EdgeS005G027082F02AtanH4 := by
  have hBridge1 : q11EdgeS005G027082F02AtanDown = N3.frac (5423937563) (1099511627776) := by simp only [q11EdgeS005G027082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5423937563 : Int) * (5423937563 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (29419098687322378969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G027082F02AtanDown * q11EdgeS005G027082F02AtanDown) = N3.frac (29419098687322378969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082F02AtanDown ^ 2) = (q11EdgeS005G027082F02AtanDown * q11EdgeS005G027082F02AtanDown) := pow_two q11EdgeS005G027082F02AtanDown
  have hBridge8 : (q11EdgeS005G027082F02AtanDown ^ 2) = N3.frac (29419098687322378969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G027082F02AtanDown ^ 2)) = N3.frac (-29419098687322378969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (29419098687322378969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G027082F02AtanH4 = N3.frac (1208901749442975910941565) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_83e5f06319ad21fa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G027082F02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G027082F02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-29419098687322378969 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-2674463517029307179 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G027082F02AtanDown ^ 2)) * q11EdgeS005G027082F02AtanH5) = N3.frac (-2674463517029307179) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-2674463517029307179 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1208901749442975910941565 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G027082F02AtanDown ^ 2)) * q11EdgeS005G027082F02AtanH5)) = N3.frac (1208901749442975910941565) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1208901749442975910941565 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1208901749442975910941565 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G027082F02AtanDown ^ 2)) * q11EdgeS005G027082F02AtanH5)) = q11EdgeS005G027082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G027082F02AtanDown ^ 2) 4 1 q11EdgeS005G027082F02AtanH5 q11EdgeS005G027082F02AtanH4 q11EdgeS005G027082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_db423b54ac55bbb0 : q11EdgeS005G027082F02AtanH3 = N3.frac (13153265782379035286772445565019481372575585261389) (((63 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G027082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082F02AtanH3_exact : hsum (-q11EdgeS005G027082F02AtanDown ^ 2) 3 3 = q11EdgeS005G027082F02AtanH3 := by
  have hBridge1 : q11EdgeS005G027082F02AtanDown = N3.frac (5423937563) (1099511627776) := by simp only [q11EdgeS005G027082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5423937563 : Int) * (5423937563 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (29419098687322378969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G027082F02AtanDown * q11EdgeS005G027082F02AtanDown) = N3.frac (29419098687322378969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082F02AtanDown ^ 2) = (q11EdgeS005G027082F02AtanDown * q11EdgeS005G027082F02AtanDown) := pow_two q11EdgeS005G027082F02AtanDown
  have hBridge8 : (q11EdgeS005G027082F02AtanDown ^ 2) = N3.frac (29419098687322378969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G027082F02AtanDown ^ 2)) = N3.frac (-29419098687322378969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (29419098687322378969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G027082F02AtanH3 = N3.frac (13153265782379035286772445565019481372575585261389) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_db423b54ac55bbb0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G027082F02AtanH4 = N3.frac (1208901749442975910941565) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_83e5f06319ad21fa
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-29419098687322378969 : Int) * (1208901749442975910941565 : Int) * (((9 * 2 ^ 160 : Nat) : Int) : Int) = (-35564799870139580102561346723686332543946485 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G027082F02AtanDown ^ 2)) * q11EdgeS005G027082F02AtanH4) = N3.frac (-35564799870139580102561346723686332543946485) (((9 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 160 : Nat) : Int) + (-35564799870139580102561346723686332543946485 : Int) * 7) * (((63 * 2 ^ 160 : Nat) : Int) : Int) = (13153265782379035286772445565019481372575585261389 : Int) * 7 * ((9 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G027082F02AtanDown ^ 2)) * q11EdgeS005G027082F02AtanH4)) = N3.frac (13153265782379035286772445565019481372575585261389) (((63 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (13153265782379035286772445565019481372575585261389 : Int) * ((63 * 2 ^ 160 : Nat) : Int) = (13153265782379035286772445565019481372575585261389 : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G027082F02AtanDown ^ 2)) * q11EdgeS005G027082F02AtanH4)) = q11EdgeS005G027082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G027082F02AtanDown ^ 2) 3 2 q11EdgeS005G027082F02AtanH4 q11EdgeS005G027082F02AtanH3 q11EdgeS005G027082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_99b6d81a7f75f720 : q11EdgeS005G027082F02AtanH2 = N3.frac (111309430294917650816542725945536103457541904408358787405142453775528406183) (((315 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G027082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082F02AtanH2_exact : hsum (-q11EdgeS005G027082F02AtanDown ^ 2) 2 4 = q11EdgeS005G027082F02AtanH2 := by
  have hBridge1 : q11EdgeS005G027082F02AtanDown = N3.frac (5423937563) (1099511627776) := by simp only [q11EdgeS005G027082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5423937563 : Int) * (5423937563 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (29419098687322378969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G027082F02AtanDown * q11EdgeS005G027082F02AtanDown) = N3.frac (29419098687322378969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082F02AtanDown ^ 2) = (q11EdgeS005G027082F02AtanDown * q11EdgeS005G027082F02AtanDown) := pow_two q11EdgeS005G027082F02AtanDown
  have hBridge8 : (q11EdgeS005G027082F02AtanDown ^ 2) = N3.frac (29419098687322378969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G027082F02AtanDown ^ 2)) = N3.frac (-29419098687322378969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (29419098687322378969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G027082F02AtanH2 = N3.frac (111309430294917650816542725945536103457541904408358787405142453775528406183) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_99b6d81a7f75f720
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G027082F02AtanH3 = N3.frac (13153265782379035286772445565019481372575585261389) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_db423b54ac55bbb0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-29419098687322378969 : Int) * (13153265782379035286772445565019481372575585261389 : Int) * (((63 * 2 ^ 240 : Nat) : Int) : Int) = (-386957224112389441003320253552607917916218961041391303747381181327941 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G027082F02AtanDown ^ 2)) * q11EdgeS005G027082F02AtanH3) = N3.frac (-386957224112389441003320253552607917916218961041391303747381181327941) (((63 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 240 : Nat) : Int) + (-386957224112389441003320253552607917916218961041391303747381181327941 : Int) * 5) * (((315 * 2 ^ 240 : Nat) : Int) : Int) = (111309430294917650816542725945536103457541904408358787405142453775528406183 : Int) * 5 * ((63 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G027082F02AtanDown ^ 2)) * q11EdgeS005G027082F02AtanH3)) = N3.frac (111309430294917650816542725945536103457541904408358787405142453775528406183) (((315 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (111309430294917650816542725945536103457541904408358787405142453775528406183 : Int) * ((315 * 2 ^ 240 : Nat) : Int) = (111309430294917650816542725945536103457541904408358787405142453775528406183 : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G027082F02AtanDown ^ 2)) * q11EdgeS005G027082F02AtanH3)) = q11EdgeS005G027082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G027082F02AtanDown ^ 2) 2 3 q11EdgeS005G027082F02AtanH3 q11EdgeS005G027082F02AtanH2 q11EdgeS005G027082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_977f1ed4cb1b1dfb : q11EdgeS005G027082F02AtanH1 = N3.frac (224275364148580882837773990618298018172217101208769128497230575819573289841030641969424282639575153) (((315 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G027082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082F02AtanH1_exact : hsum (-q11EdgeS005G027082F02AtanDown ^ 2) 1 5 = q11EdgeS005G027082F02AtanH1 := by
  have hBridge1 : q11EdgeS005G027082F02AtanDown = N3.frac (5423937563) (1099511627776) := by simp only [q11EdgeS005G027082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5423937563 : Int) * (5423937563 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (29419098687322378969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G027082F02AtanDown * q11EdgeS005G027082F02AtanDown) = N3.frac (29419098687322378969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082F02AtanDown ^ 2) = (q11EdgeS005G027082F02AtanDown * q11EdgeS005G027082F02AtanDown) := pow_two q11EdgeS005G027082F02AtanDown
  have hBridge8 : (q11EdgeS005G027082F02AtanDown ^ 2) = N3.frac (29419098687322378969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G027082F02AtanDown ^ 2)) = N3.frac (-29419098687322378969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (29419098687322378969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G027082F02AtanH1 = N3.frac (224275364148580882837773990618298018172217101208769128497230575819573289841030641969424282639575153) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_977f1ed4cb1b1dfb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G027082F02AtanH2 = N3.frac (111309430294917650816542725945536103457541904408358787405142453775528406183) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_99b6d81a7f75f720
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-29419098687322378969 : Int) * (111309430294917650816542725945536103457541904408358787405142453775528406183 : Int) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (-3274623114675813703288529504953861066873638679412347208793001759781365936615782986736488765327 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G027082F02AtanDown ^ 2)) * q11EdgeS005G027082F02AtanH2) = N3.frac (-3274623114675813703288529504953861066873638679412347208793001759781365936615782986736488765327) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 320 : Nat) : Int) + (-3274623114675813703288529504953861066873638679412347208793001759781365936615782986736488765327 : Int) * 3) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (224275364148580882837773990618298018172217101208769128497230575819573289841030641969424282639575153 : Int) * 3 * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G027082F02AtanDown ^ 2)) * q11EdgeS005G027082F02AtanH2)) = N3.frac (224275364148580882837773990618298018172217101208769128497230575819573289841030641969424282639575153) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (224275364148580882837773990618298018172217101208769128497230575819573289841030641969424282639575153 : Int) * ((315 * 2 ^ 320 : Nat) : Int) = (224275364148580882837773990618298018172217101208769128497230575819573289841030641969424282639575153 : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G027082F02AtanDown ^ 2)) * q11EdgeS005G027082F02AtanH2)) = q11EdgeS005G027082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G027082F02AtanDown ^ 2) 1 4 q11EdgeS005G027082F02AtanH2 q11EdgeS005G027082F02AtanH1 q11EdgeS005G027082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d7b99da456a77303 : q11EdgeS005G027082F02AtanH0 = N3.frac (813402113618305183477230666804239516540939389224355723593063106448342367107072525782973197936603613548901878136468038256183) (((315 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G027082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082F02AtanH0_exact : hsum (-q11EdgeS005G027082F02AtanDown ^ 2) 0 6 = q11EdgeS005G027082F02AtanH0 := by
  have hBridge1 : q11EdgeS005G027082F02AtanDown = N3.frac (5423937563) (1099511627776) := by simp only [q11EdgeS005G027082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5423937563 : Int) * (5423937563 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (29419098687322378969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G027082F02AtanDown * q11EdgeS005G027082F02AtanDown) = N3.frac (29419098687322378969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082F02AtanDown ^ 2) = (q11EdgeS005G027082F02AtanDown * q11EdgeS005G027082F02AtanDown) := pow_two q11EdgeS005G027082F02AtanDown
  have hBridge8 : (q11EdgeS005G027082F02AtanDown ^ 2) = N3.frac (29419098687322378969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G027082F02AtanDown ^ 2)) = N3.frac (-29419098687322378969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (29419098687322378969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G027082F02AtanH0 = N3.frac (813402113618305183477230666804239516540939389224355723593063106448342367107072525782973197936603613548901878136468038256183) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d7b99da456a77303
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G027082F02AtanH1 = N3.frac (224275364148580882837773990618298018172217101208769128497230575819573289841030641969424282639575153) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_977f1ed4cb1b1dfb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-29419098687322378969 : Int) * (224275364148580882837773990618298018172217101208769128497230575819573289841030641969424282639575153 : Int) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (-6597979071022264383872376709223872917935516849682948594590861961633828232450525365088346639803353407621034947422157257 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G027082F02AtanDown ^ 2)) * q11EdgeS005G027082F02AtanH1) = N3.frac (-6597979071022264383872376709223872917935516849682948594590861961633828232450525365088346639803353407621034947422157257) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 400 : Nat) : Int) + (-6597979071022264383872376709223872917935516849682948594590861961633828232450525365088346639803353407621034947422157257 : Int) * 1) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (813402113618305183477230666804239516540939389224355723593063106448342367107072525782973197936603613548901878136468038256183 : Int) * 1 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G027082F02AtanDown ^ 2)) * q11EdgeS005G027082F02AtanH1)) = N3.frac (813402113618305183477230666804239516540939389224355723593063106448342367107072525782973197936603613548901878136468038256183) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (813402113618305183477230666804239516540939389224355723593063106448342367107072525782973197936603613548901878136468038256183 : Int) * ((315 * 2 ^ 400 : Nat) : Int) = (813402113618305183477230666804239516540939389224355723593063106448342367107072525782973197936603613548901878136468038256183 : Int) * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G027082F02AtanDown ^ 2)) * q11EdgeS005G027082F02AtanH1)) = q11EdgeS005G027082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G027082F02AtanDown ^ 2) 0 5 q11EdgeS005G027082F02AtanH1 q11EdgeS005G027082F02AtanH0 q11EdgeS005G027082F02AtanH1_exact hBridge33
theorem q11EdgeS005G027082F02AtanP0_exact : (q11EdgeS005G027082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G027082F02AtanP0 := by
  have hBridge1 : q11EdgeS005G027082F02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G027082F02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G027082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_5b7cbc72d4cc250e : q11EdgeS005G027082F02AtanP1 = N3.frac (29419098687322378969) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G027082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082F02AtanP1_exact : (q11EdgeS005G027082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G027082F02AtanP1 := by
  have hBridge1 : q11EdgeS005G027082F02AtanP1 = N3.frac (29419098687322378969) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5b7cbc72d4cc250e
  have hBridge2 : q11EdgeS005G027082F02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G027082F02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G027082F02AtanDown = N3.frac (5423937563) (1099511627776) := by simp only [q11EdgeS005G027082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5423937563 : Int) * (5423937563 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (29419098687322378969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G027082F02AtanDown * q11EdgeS005G027082F02AtanDown) = N3.frac (29419098687322378969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082F02AtanDown ^ 2) = (q11EdgeS005G027082F02AtanDown * q11EdgeS005G027082F02AtanDown) := pow_two q11EdgeS005G027082F02AtanDown
  have hBridge10 : (q11EdgeS005G027082F02AtanDown ^ 2) = N3.frac (29419098687322378969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (29419098687322378969 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (29419098687322378969 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G027082F02AtanP0 * (q11EdgeS005G027082F02AtanDown ^ 2)) = N3.frac (29419098687322378969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (29419098687322378969 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (29419098687322378969 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G027082F02AtanP0 * (q11EdgeS005G027082F02AtanDown ^ 2)) = q11EdgeS005G027082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082F02AtanDown ^ 2) 0 q11EdgeS005G027082F02AtanP0 q11EdgeS005G027082F02AtanP1 q11EdgeS005G027082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_76eaefd9857be06e : q11EdgeS005G027082F02AtanP2 = N3.frac (865483367574413321376352555605653502961) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G027082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082F02AtanP2_exact : (q11EdgeS005G027082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G027082F02AtanP2 := by
  have hBridge1 : q11EdgeS005G027082F02AtanP2 = N3.frac (865483367574413321376352555605653502961) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_76eaefd9857be06e
  have hBridge2 : q11EdgeS005G027082F02AtanP1 = N3.frac (29419098687322378969) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5b7cbc72d4cc250e
  have hBridge3 : q11EdgeS005G027082F02AtanDown = N3.frac (5423937563) (1099511627776) := by simp only [q11EdgeS005G027082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5423937563 : Int) * (5423937563 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (29419098687322378969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G027082F02AtanDown * q11EdgeS005G027082F02AtanDown) = N3.frac (29419098687322378969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082F02AtanDown ^ 2) = (q11EdgeS005G027082F02AtanDown * q11EdgeS005G027082F02AtanDown) := pow_two q11EdgeS005G027082F02AtanDown
  have hBridge10 : (q11EdgeS005G027082F02AtanDown ^ 2) = N3.frac (29419098687322378969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (29419098687322378969 : Int) * (29419098687322378969 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (865483367574413321376352555605653502961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G027082F02AtanP1 * (q11EdgeS005G027082F02AtanDown ^ 2)) = N3.frac (865483367574413321376352555605653502961) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (865483367574413321376352555605653502961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (865483367574413321376352555605653502961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G027082F02AtanP1 * (q11EdgeS005G027082F02AtanDown ^ 2)) = q11EdgeS005G027082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082F02AtanDown ^ 2) 1 q11EdgeS005G027082F02AtanP1 q11EdgeS005G027082F02AtanP2 q11EdgeS005G027082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_87187774fa073f65 : q11EdgeS005G027082F02AtanP3 = N3.frac (25461740602907774953423649898792549656593571459062805627209) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G027082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082F02AtanP3_exact : (q11EdgeS005G027082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G027082F02AtanP3 := by
  have hBridge1 : q11EdgeS005G027082F02AtanP3 = N3.frac (25461740602907774953423649898792549656593571459062805627209) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_87187774fa073f65
  have hBridge2 : q11EdgeS005G027082F02AtanP2 = N3.frac (865483367574413321376352555605653502961) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_76eaefd9857be06e
  have hBridge3 : q11EdgeS005G027082F02AtanDown = N3.frac (5423937563) (1099511627776) := by simp only [q11EdgeS005G027082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5423937563 : Int) * (5423937563 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (29419098687322378969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G027082F02AtanDown * q11EdgeS005G027082F02AtanDown) = N3.frac (29419098687322378969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082F02AtanDown ^ 2) = (q11EdgeS005G027082F02AtanDown * q11EdgeS005G027082F02AtanDown) := pow_two q11EdgeS005G027082F02AtanDown
  have hBridge10 : (q11EdgeS005G027082F02AtanDown ^ 2) = N3.frac (29419098687322378969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (865483367574413321376352555605653502961 : Int) * (29419098687322378969 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (25461740602907774953423649898792549656593571459062805627209 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G027082F02AtanP2 * (q11EdgeS005G027082F02AtanDown ^ 2)) = N3.frac (25461740602907774953423649898792549656593571459062805627209) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (25461740602907774953423649898792549656593571459062805627209 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (25461740602907774953423649898792549656593571459062805627209 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G027082F02AtanP2 * (q11EdgeS005G027082F02AtanDown ^ 2)) = q11EdgeS005G027082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082F02AtanDown ^ 2) 2 q11EdgeS005G027082F02AtanP2 q11EdgeS005G027082F02AtanP3 q11EdgeS005G027082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_01026b40691b8093 : q11EdgeS005G027082F02AtanP4 = N3.frac (749061459547947040198868031783884319762263935507129198896960996358930035767521) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G027082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082F02AtanP4_exact : (q11EdgeS005G027082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G027082F02AtanP4 := by
  have hBridge1 : q11EdgeS005G027082F02AtanP4 = N3.frac (749061459547947040198868031783884319762263935507129198896960996358930035767521) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_01026b40691b8093
  have hBridge2 : q11EdgeS005G027082F02AtanP3 = N3.frac (25461740602907774953423649898792549656593571459062805627209) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_87187774fa073f65
  have hBridge3 : q11EdgeS005G027082F02AtanDown = N3.frac (5423937563) (1099511627776) := by simp only [q11EdgeS005G027082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5423937563 : Int) * (5423937563 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (29419098687322378969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G027082F02AtanDown * q11EdgeS005G027082F02AtanDown) = N3.frac (29419098687322378969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082F02AtanDown ^ 2) = (q11EdgeS005G027082F02AtanDown * q11EdgeS005G027082F02AtanDown) := pow_two q11EdgeS005G027082F02AtanDown
  have hBridge10 : (q11EdgeS005G027082F02AtanDown ^ 2) = N3.frac (29419098687322378969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (25461740602907774953423649898792549656593571459062805627209 : Int) * (29419098687322378969 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (749061459547947040198868031783884319762263935507129198896960996358930035767521 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G027082F02AtanP3 * (q11EdgeS005G027082F02AtanDown ^ 2)) = N3.frac (749061459547947040198868031783884319762263935507129198896960996358930035767521) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (749061459547947040198868031783884319762263935507129198896960996358930035767521 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (749061459547947040198868031783884319762263935507129198896960996358930035767521 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G027082F02AtanP3 * (q11EdgeS005G027082F02AtanDown ^ 2)) = q11EdgeS005G027082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082F02AtanDown ^ 2) 3 q11EdgeS005G027082F02AtanP3 q11EdgeS005G027082F02AtanP4 q11EdgeS005G027082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e2c8df9499489144 : q11EdgeS005G027082F02AtanP5 = N3.frac (22036713001310794044906757105625458090331454955045462267043617899563408619212544707218793543665849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G027082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082F02AtanP5_exact : (q11EdgeS005G027082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G027082F02AtanP5 := by
  have hBridge1 : q11EdgeS005G027082F02AtanP5 = N3.frac (22036713001310794044906757105625458090331454955045462267043617899563408619212544707218793543665849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e2c8df9499489144
  have hBridge2 : q11EdgeS005G027082F02AtanP4 = N3.frac (749061459547947040198868031783884319762263935507129198896960996358930035767521) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_01026b40691b8093
  have hBridge3 : q11EdgeS005G027082F02AtanDown = N3.frac (5423937563) (1099511627776) := by simp only [q11EdgeS005G027082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5423937563 : Int) * (5423937563 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (29419098687322378969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G027082F02AtanDown * q11EdgeS005G027082F02AtanDown) = N3.frac (29419098687322378969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082F02AtanDown ^ 2) = (q11EdgeS005G027082F02AtanDown * q11EdgeS005G027082F02AtanDown) := pow_two q11EdgeS005G027082F02AtanDown
  have hBridge10 : (q11EdgeS005G027082F02AtanDown ^ 2) = N3.frac (29419098687322378969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (749061459547947040198868031783884319762263935507129198896960996358930035767521 : Int) * (29419098687322378969 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (22036713001310794044906757105625458090331454955045462267043617899563408619212544707218793543665849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G027082F02AtanP4 * (q11EdgeS005G027082F02AtanDown ^ 2)) = N3.frac (22036713001310794044906757105625458090331454955045462267043617899563408619212544707218793543665849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (22036713001310794044906757105625458090331454955045462267043617899563408619212544707218793543665849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (22036713001310794044906757105625458090331454955045462267043617899563408619212544707218793543665849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G027082F02AtanP4 * (q11EdgeS005G027082F02AtanDown ^ 2)) = q11EdgeS005G027082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082F02AtanDown ^ 2) 4 q11EdgeS005G027082F02AtanP4 q11EdgeS005G027082F02AtanP5 q11EdgeS005G027082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_eef20b1e5b833b19 : q11EdgeS005G027082F02AtanP6 = N3.frac (648300234529762383182955266436302214475888593142091366322368440194553496599211454190856662316763657002671115881129681) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G027082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082F02AtanP6_exact : (q11EdgeS005G027082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G027082F02AtanP6 := by
  have hBridge1 : q11EdgeS005G027082F02AtanP6 = N3.frac (648300234529762383182955266436302214475888593142091366322368440194553496599211454190856662316763657002671115881129681) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_eef20b1e5b833b19
  have hBridge2 : q11EdgeS005G027082F02AtanP5 = N3.frac (22036713001310794044906757105625458090331454955045462267043617899563408619212544707218793543665849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e2c8df9499489144
  have hBridge3 : q11EdgeS005G027082F02AtanDown = N3.frac (5423937563) (1099511627776) := by simp only [q11EdgeS005G027082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5423937563 : Int) * (5423937563 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (29419098687322378969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G027082F02AtanDown * q11EdgeS005G027082F02AtanDown) = N3.frac (29419098687322378969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082F02AtanDown ^ 2) = (q11EdgeS005G027082F02AtanDown * q11EdgeS005G027082F02AtanDown) := pow_two q11EdgeS005G027082F02AtanDown
  have hBridge10 : (q11EdgeS005G027082F02AtanDown ^ 2) = N3.frac (29419098687322378969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (22036713001310794044906757105625458090331454955045462267043617899563408619212544707218793543665849 : Int) * (29419098687322378969 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (648300234529762383182955266436302214475888593142091366322368440194553496599211454190856662316763657002671115881129681 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G027082F02AtanP5 * (q11EdgeS005G027082F02AtanDown ^ 2)) = N3.frac (648300234529762383182955266436302214475888593142091366322368440194553496599211454190856662316763657002671115881129681) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (648300234529762383182955266436302214475888593142091366322368440194553496599211454190856662316763657002671115881129681 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (648300234529762383182955266436302214475888593142091366322368440194553496599211454190856662316763657002671115881129681 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G027082F02AtanP5 * (q11EdgeS005G027082F02AtanDown ^ 2)) = q11EdgeS005G027082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082F02AtanDown ^ 2) 5 q11EdgeS005G027082F02AtanP5 q11EdgeS005G027082F02AtanP6 q11EdgeS005G027082F02AtanP5_exact hBridge19
def q11EdgeS005G027082F02AtanSeries : QI := ⟨((69336670543322470406110460629911127831486948750437918669724474325472594638357979571181637942160511714890118048484061387785702814711584200113356129090762572407 : Rat) / (4095 * 2 ^ 520)), ((69336670556106030719654448819634062683815608106392999323650226806827830721856243383298127186988248582012114800799906640517744567868766250280596282799588507017 : Rat) / (4095 * 2 ^ 520))⟩
def q11EdgeS005G027082F02AtanShifted : QI := ⟨((334994955316637931426540725255658698633579257518597569555024793626948140653209418243072159477959287179960072842525165663675014849960685890729888660391862832469565146222031559 : Rat) / (390529632568359375 * 2 ^ 520)), ((334994955317857066743547345148537973157808263630523971253961646085467320162846162902255784563870192865438653172498815800180529962675958428326520158210587044259887511587261753 : Rat) / (390529632568359375 * 2 ^ 520))⟩
def q11EdgeS005G027082F02AtanPositive : QI := ⟨((1770584406360369926890358893748316432017594719454196624917654929066588784763035805516708392499755929996986512827306010964385762351845141154137459112572589696056923373153284807 : Rat) / (390529632568359375 * 2 ^ 520)), ((1770584406361589062214067780910863057020675731470377535880755356114381139429139589252068851533805406833588588671316949862657717950311592937125462943169014250123935898757762361 : Rat) / (390529632568359375 * 2 ^ 520))⟩
def q11EdgeS005G027082F02AtanValue : QI := ⟨((726164021973 : Rat) / 549755813888), ((363082010987 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_2e12bc2588a39625 : q11EdgeS005G027082F02AtanSeries.lo = N3.frac (69336670543322470406110460629911127831486948750437918669724474325472594638357979571181637942160511714890118048484061387785702814711584200113356129090762572407) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G027082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_aefc2f1f08a26111 : q11EdgeS005G027082F02AtanSeries.hi = N3.frac (69336670556106030719654448819634062683815608106392999323650226806827830721856243383298127186988248582012114800799906640517744567868766250280596282799588507017) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G027082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082F02AtanSeries_exact : atser q11EdgeS005G027082F02AtanRatio = q11EdgeS005G027082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G027082F02AtanRatio q11EdgeS005G027082F02AtanDown q11EdgeS005G027082F02AtanUp q11EdgeS005G027082F02AtanH0 q11EdgeS005G027082F02AtanP6 q11EdgeS005G027082F02AtanSeries
    q11EdgeS005G027082F02AtanDown_exact q11EdgeS005G027082F02AtanUp_exact q11EdgeS005G027082F02AtanH0_exact q11EdgeS005G027082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G027082F02AtanDown = N3.frac (5423937563) (1099511627776) := by simp only [q11EdgeS005G027082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G027082F02AtanUp = N3.frac (1355984391) (274877906944) := by simp only [q11EdgeS005G027082F02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G027082F02AtanH0 = N3.frac (813402113618305183477230666804239516540939389224355723593063106448342367107072525782973197936603613548901878136468038256183) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d7b99da456a77303
  have hBridge7 : q11EdgeS005G027082F02AtanP6 = N3.frac (648300234529762383182955266436302214475888593142091366322368440194553496599211454190856662316763657002671115881129681) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_eef20b1e5b833b19
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (5423937563 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G027082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (5423937563 : Int) * (813402113618305183477230666804239516540939389224355723593063106448342367107072525782973197936603613548901878136468038256183 : Int) * (((315 * 2 ^ 440 : Nat) : Int) : Int) = (4411842277877919329059758368895051881415360980520260443670460309294631684036386315559554314110578432169424634225637432846631990702029 : Int) * 1099511627776 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G027082F02AtanDown * q11EdgeS005G027082F02AtanH0) = N3.frac (4411842277877919329059758368895051881415360980520260443670460309294631684036386315559554314110578432169424634225637432846631990702029) (((315 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (5423937563 : Int) * (648300234529762383182955266436302214475888593142091366322368440194553496599211454190856662316763657002671115881129681 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (3516339994167687831610430570972532727915854498146613558173887349896957738217455762565641221888701003810035856762785119650107403 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G027082F02AtanDown * q11EdgeS005G027082F02AtanP6) = N3.frac (3516339994167687831610430570972532727915854498146613558173887349896957738217455762565641221888701003810035856762785119650107403) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (3516339994167687831610430570972532727915854498146613558173887349896957738217455762565641221888701003810035856762785119650107403 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (3516339994167687831610430570972532727915854498146613558173887349896957738217455762565641221888701003810035856762785119650107403 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G027082F02AtanDown * q11EdgeS005G027082F02AtanP6) / (13 : Rat)) = N3.frac (3516339994167687831610430570972532727915854498146613558173887349896957738217455762565641221888701003810035856762785119650107403) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : ((4411842277877919329059758368895051881415360980520260443670460309294631684036386315559554314110578432169424634225637432846631990702029 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (3516339994167687831610430570972532727915854498146613558173887349896957738217455762565641221888701003810035856762785119650107403 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (69336670543322470406110460629911127831486948750437918669724474325472594638357979571181637942160511714890118048484061387785702814711584200113356129090762572407 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G027082F02AtanDown * q11EdgeS005G027082F02AtanH0) - ((q11EdgeS005G027082F02AtanDown * q11EdgeS005G027082F02AtanP6) / (13 : Rat))) = N3.frac (69336670543322470406110460629911127831486948750437918669724474325472594638357979571181637942160511714890118048484061387785702814711584200113356129090762572407) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt37 : ((4411842277877919329059758368895051881415360980520260443670460309294631684036386315559554314110578432169424634225637432846631990702029 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (3516339994167687831610430570972532727915854498146613558173887349896957738217455762565641221888701003810035856762785119650107403 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (69336670543322470406110460632126422027812592084352489929437169944059582972190346112831186972595595089967115178900415357575584447111906789873910754470330236297 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G027082F02AtanDown * q11EdgeS005G027082F02AtanH0) + ((q11EdgeS005G027082F02AtanDown * q11EdgeS005G027082F02AtanP6) / (13 : Rat))) = N3.frac (69336670543322470406110460632126422027812592084352489929437169944059582972190346112831186972595595089967115178900415357575584447111906789873910754470330236297) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1355984391 : Int) * 1099511627776 - (5423937563 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G027082F02AtanUp - q11EdgeS005G027082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt47 : ((69336670543322470406110460632126422027812592084352489929437169944059582972190346112831186972595595089967115178900415357575584447111906789873910754470330236297 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 520 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (69336670556106030719654448819634062683815608106392999323650226806827830721856243383298127186988248582012114800799906640517744567868766250280596282799588507017 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G027082F02AtanDown * q11EdgeS005G027082F02AtanH0) + ((q11EdgeS005G027082F02AtanDown * q11EdgeS005G027082F02AtanP6) / (13 : Rat))) + (q11EdgeS005G027082F02AtanUp - q11EdgeS005G027082F02AtanDown)) = N3.frac (69336670556106030719654448819634062683815608106392999323650226806827830721856243383298127186988248582012114800799906640517744567868766250280596282799588507017) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G027082F02AtanSeries.lo = N3.frac (69336670543322470406110460629911127831486948750437918669724474325472594638357979571181637942160511714890118048484061387785702814711584200113356129090762572407) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2e12bc2588a39625
  have hBridge52 : q11EdgeS005G027082F02AtanSeries.hi = N3.frac (69336670556106030719654448819634062683815608106392999323650226806827830721856243383298127186988248582012114800799906640517744567868766250280596282799588507017) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_aefc2f1f08a26111
  have hInt53 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt54 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (69336670543322470406110460629911127831486948750437918669724474325472594638357979571181637942160511714890118048484061387785702814711584200113356129090762572407 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (69336670543322470406110460629911127831486948750437918669724474325472594638357979571181637942160511714890118048484061387785702814711584200113356129090762572407 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G027082F02AtanDown * q11EdgeS005G027082F02AtanH0) - ((q11EdgeS005G027082F02AtanDown * q11EdgeS005G027082F02AtanP6) / (13 : Rat))) = q11EdgeS005G027082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt58 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (69336670556106030719654448819634062683815608106392999323650226806827830721856243383298127186988248582012114800799906640517744567868766250280596282799588507017 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (69336670556106030719654448819634062683815608106392999323650226806827830721856243383298127186988248582012114800799906640517744567868766250280596282799588507017 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G027082F02AtanDown * q11EdgeS005G027082F02AtanH0) + ((q11EdgeS005G027082F02AtanDown * q11EdgeS005G027082F02AtanP6) / (13 : Rat))) + (q11EdgeS005G027082F02AtanUp - q11EdgeS005G027082F02AtanDown)) = q11EdgeS005G027082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_50d8ca206781b9b7 : q11EdgeS005G027082F02AtanShifted.lo = N3.frac (334994955316637931426540725255658698633579257518597569555024793626948140653209418243072159477959287179960072842525165663675014849960685890729888660391862832469565146222031559) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G027082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_db00274eb81e4307 : q11EdgeS005G027082F02AtanShifted.hi = N3.frac (334994955317857066743547345148537973157808263630523971253961646085467320162846162902255784563870192865438653172498815800180529962675958428326520158210587044259887511587261753) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G027082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082F02AtanShifted_exact : atanS q11EdgeS005G027082F02AtanReduced = q11EdgeS005G027082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G027082F02AtanReduced q11EdgeS005G027082F02AtanRatio q11EdgeS005G027082F02AtanIndex q11EdgeS005G027082F02AtanSeries q11EdgeS005G027082F02AtanShifted
    q11EdgeS005G027082F02AtanIndex_exact q11EdgeS005G027082F02AtanRatio_exact q11EdgeS005G027082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G027082F02AtanSeries.lo = N3.frac (69336670543322470406110460629911127831486948750437918669724474325472594638357979571181637942160511714890118048484061387785702814711584200113356129090762572407) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2e12bc2588a39625
  have hBridge9 : q11EdgeS005G027082F02AtanSeries.hi = N3.frac (69336670556106030719654448819634062683815608106392999323650226806827830721856243383298127186988248582012114800799906640517744567868766250280596282799588507017) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_aefc2f1f08a26111
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt12 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt13 : ((244978663126864154172 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (69336670543322470406110460629911127831486948750437918669724474325472594638357979571181637942160511714890118048484061387785702814711584200113356129090762572407 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) = (334994955316637931426540725255658698633579257518597569555024793626948140653209418243072159477959287179960072842525165663675014849960685890729888660391862832469565146222031559 : Int) * 1000000000000000000000 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G027082F02AtanSeries.lo) = N3.frac (334994955316637931426540725255658698633579257518597569555024793626948140653209418243072159477959287179960072842525165663675014849960685890729888660391862832469565146222031559) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt17 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt18 : ((244978663126864154174 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (69336670556106030719654448819634062683815608106392999323650226806827830721856243383298127186988248582012114800799906640517744567868766250280596282799588507017 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) = (334994955317857066743547345148537973157808263630523971253961646085467320162846162902255784563870192865438653172498815800180529962675958428326520158210587044259887511587261753 : Int) * 1000000000000000000000 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G027082F02AtanSeries.hi) = N3.frac (334994955317857066743547345148537973157808263630523971253961646085467320162846162902255784563870192865438653172498815800180529962675958428326520158210587044259887511587261753) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G027082F02AtanShifted.lo = N3.frac (334994955316637931426540725255658698633579257518597569555024793626948140653209418243072159477959287179960072842525165663675014849960685890729888660391862832469565146222031559) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_50d8ca206781b9b7
  have hBridge21 : q11EdgeS005G027082F02AtanShifted.hi = N3.frac (334994955317857066743547345148537973157808263630523971253961646085467320162846162902255784563870192865438653172498815800180529962675958428326520158210587044259887511587261753) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_db00274eb81e4307
  have hInt22 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt23 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt24 : (334994955316637931426540725255658698633579257518597569555024793626948140653209418243072159477959287179960072842525165663675014849960685890729888660391862832469565146222031559 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) = (334994955316637931426540725255658698633579257518597569555024793626948140653209418243072159477959287179960072842525165663675014849960685890729888660391862832469565146222031559 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G027082F02AtanSeries.lo) = q11EdgeS005G027082F02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt27 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt28 : (334994955317857066743547345148537973157808263630523971253961646085467320162846162902255784563870192865438653172498815800180529962675958428326520158210587044259887511587261753 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) = (334994955317857066743547345148537973157808263630523971253961646085467320162846162902255784563870192865438653172498815800180529962675958428326520158210587044259887511587261753 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G027082F02AtanSeries.hi) = q11EdgeS005G027082F02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G027082F02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_e9da5df023cdb8f5 : q11EdgeS005G027082F02AtanPositive.lo = N3.frac (1770584406360369926890358893748316432017594719454196624917654929066588784763035805516708392499755929996986512827306010964385762351845141154137459112572589696056923373153284807) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G027082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_dc8ea1bc91a5f5f0 : q11EdgeS005G027082F02AtanPositive.hi = N3.frac (1770584406361589062214067780910863057020675731470377535880755356114381139429139589252068851533805406833588588671316949862657717950311592937125462943169014250123935898757762361) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G027082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082F02AtanPositive_exact : atanP q11EdgeS005G027082F02AtanMagnitude = q11EdgeS005G027082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G027082F02AtanMagnitude q11EdgeS005G027082F02AtanReduced q11EdgeS005G027082F02AtanShifted q11EdgeS005G027082F02AtanPositive
    q11EdgeS005G027082F02AtanReduced_exact q11EdgeS005G027082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G027082F02AtanMagnitude = N3.frac (35399757252323183807861) (9035711206075000000000) := by simp only [q11EdgeS005G027082F02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (9035711206075000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 9035711206075000000000 < (35399757252323183807861 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G027082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G027082F02AtanShifted.lo = N3.frac (334994955316637931426540725255658698633579257518597569555024793626948140653209418243072159477959287179960072842525165663675014849960685890729888660391862832469565146222031559) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_50d8ca206781b9b7
  have hBridge24 : q11EdgeS005G027082F02AtanShifted.hi = N3.frac (334994955317857066743547345148537973157808263630523971253961646085467320162846162902255784563870192865438653172498815800180529962675958428326520158210587044259887511587261753) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_db00274eb81e4307
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt32 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt33 : ((157079632679489661923 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) - (334994955317857066743547345148537973157808263630523971253961646085467320162846162902255784563870192865438653172498815800180529962675958428326520158210587044259887511587261753 : Int) * 100000000000000000000) * (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) = (1770584406360369926890358893748316432017594719454196624917654929066588784763035805516708392499755929996986512827306010964385762351845141154137459112572589696056923373153284807 : Int) * 100000000000000000000 * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G027082F02AtanShifted.hi) = N3.frac (1770584406360369926890358893748316432017594719454196624917654929066588784763035805516708392499755929996986512827306010964385762351845141154137459112572589696056923373153284807) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt42 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt43 : ((314159265358979323847 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) - (334994955316637931426540725255658698633579257518597569555024793626948140653209418243072159477959287179960072842525165663675014849960685890729888660391862832469565146222031559 : Int) * 200000000000000000000) * (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) = (1770584406361589062214067780910863057020675731470377535880755356114381139429139589252068851533805406833588588671316949862657717950311592937125462943169014250123935898757762361 : Int) * 200000000000000000000 * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G027082F02AtanShifted.lo) = N3.frac (1770584406361589062214067780910863057020675731470377535880755356114381139429139589252068851533805406833588588671316949862657717950311592937125462943169014250123935898757762361) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G027082F02AtanPositive.lo = N3.frac (1770584406360369926890358893748316432017594719454196624917654929066588784763035805516708392499755929996986512827306010964385762351845141154137459112572589696056923373153284807) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e9da5df023cdb8f5
  have hBridge46 : q11EdgeS005G027082F02AtanPositive.hi = N3.frac (1770584406361589062214067780910863057020675731470377535880755356114381139429139589252068851533805406833588588671316949862657717950311592937125462943169014250123935898757762361) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dc8ea1bc91a5f5f0
  have hInt47 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt48 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt49 : (1770584406360369926890358893748316432017594719454196624917654929066588784763035805516708392499755929996986512827306010964385762351845141154137459112572589696056923373153284807 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) = (1770584406360369926890358893748316432017594719454196624917654929066588784763035805516708392499755929996986512827306010964385762351845141154137459112572589696056923373153284807 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G027082F02AtanShifted.hi) = q11EdgeS005G027082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt52 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt53 : (1770584406361589062214067780910863057020675731470377535880755356114381139429139589252068851533805406833588588671316949862657717950311592937125462943169014250123935898757762361 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) = (1770584406361589062214067780910863057020675731470377535880755356114381139429139589252068851533805406833588588671316949862657717950311592937125462943169014250123935898757762361 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G027082F02AtanShifted.lo) = q11EdgeS005G027082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G027082F02AtanValue_exact : atanI q11EdgeS005G027082F02AtanArgument = q11EdgeS005G027082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G027082F02AtanArgument q11EdgeS005G027082F02AtanMagnitude q11EdgeS005G027082F02AtanPositive q11EdgeS005G027082F02AtanValue
    q11EdgeS005G027082F02AtanMagnitude_exact q11EdgeS005G027082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G027082F02AtanArgument = N3.frac (35399757252323183807861) (9035711206075000000000) := by simp only [q11EdgeS005G027082F02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (9035711206075000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 9035711206075000000000 ≤ (35399757252323183807861 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G027082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G027082F02AtanPositive.lo = N3.frac (1770584406360369926890358893748316432017594719454196624917654929066588784763035805516708392499755929996986512827306010964385762351845141154137459112572589696056923373153284807) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e9da5df023cdb8f5
  have hBridge10 : q11EdgeS005G027082F02AtanPositive.hi = N3.frac (1770584406361589062214067780910863057020675731470377535880755356114381139429139589252068851533805406833588588671316949862657717950311592937125462943169014250123935898757762361) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dc8ea1bc91a5f5f0
  have hInt11 : 0 < ((390529632568359375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt12 : (1452328043946 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) ≤ (1770584406360369926890358893748316432017594719454196624917654929066588784763035805516708392499755929996986512827306010964385762351845141154137459112572589696056923373153284807 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 236742162424586237171150432629998054869619569492622313425223850563315425741045366150677737410767017862688511904270069951845398094143239847048178062416394770268836105899999232 rfl
  have hInt13 : (1770584406360369926890358893748316432017594719454196624917654929066588784763035805516708392499755929996986512827306010964385762351845141154137459112572589696056923373153284807 : Int) * 1099511627776 < ((1452328043946 : Int)+1) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1103711291508883858599250748220903797963095348362012717868183964672051363886668864074021365396690734490599585245965779126429068461396828608289853985433077229731163894100000767 rfl
  have hBridge14 : (rdn q11EdgeS005G027082F02AtanPositive.lo) = N3.frac (1452328043946) 1099511627776 := root129_rdn_cert (1452328043946 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((390529632568359375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt16 : ((1452328043948 : Int)-1) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) < (1770584406361589062214067780910863057020675731470377535880755356114381139429139589252068851533805406833588588671316949862657717950311592937125462943169014250123935898757762361 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 236742172741495351049898810411760739145393715575061697210726061503628862732183058560283520136864853538476903543108194474215580778760768251708260382362785783028829858494939135 rfl
  have hInt17 : (1770584406361589062214067780910863057020675731470377535880755356114381139429139589252068851533805406833588588671316949862657717950311592937125462943169014250123935898757762361 : Int) * 1099511627776 ≤ (1452328043948 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1103711281191974744720502370439141113687321202279573334082681753731737926895531171664415582670592898814811193607127654604058885776779300203629771665486686216971170141505060864 rfl
  have hBridge18 : (rup q11EdgeS005G027082F02AtanPositive.hi) = N3.frac (1452328043948) 1099511627776 := root129_rup_cert (1452328043948 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G027082F02AtanValue.lo = N3.frac (726164021973) (549755813888) := by simp only [q11EdgeS005G027082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G027082F02AtanValue.hi = N3.frac (363082010987) (274877906944) := by simp only [q11EdgeS005G027082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1452328043946 : Int) * 549755813888 = (726164021973 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G027082F02AtanPositive.lo) = q11EdgeS005G027082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1452328043948 : Int) * 274877906944 = (363082010987 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G027082F02AtanPositive.hi) = q11EdgeS005G027082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G027082F02 : EV := ⟨⟨((225536998689 : Rat) / 274877906944), ((902147994761 : Rat) / 1099511627776)⟩, ⟨((1078074215677 : Rat) / 1099511627776), ((539037107839 : Rat) / 549755813888)⟩, ⟨((726164021973 : Rat) / 549755813888), ((363082010987 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS005G027082F02AtU_exact : edge q11EdgeS005G027082F02U q11EdgeS005G027082Y = q11EdgeS005G027082F02 := by
  refine q11Edge082_exact q11EdgeS005G027082F02U q11EdgeS005G027082Y q11EdgeS005G027082F02LogArgument q11EdgeS005G027082F02AtanArgument q11EdgeS005G027082F02LogValue q11EdgeS005G027082F02AtanValue q11EdgeS005G027082F02
    q11EdgeS005G027082F02LogArgument_exact q11EdgeS005G027082F02AtanArgument_exact q11EdgeS005G027082F02LogValue_exact q11EdgeS005G027082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G027082F02U = N3.frac (35399757252323183807861) (13704999256244439445000) := by simp only [q11EdgeS005G027082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 13704999256244439445000 ≤ (35399757252323183807861 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G027082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (2740999851248887889 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 2740999851248887889 ≤ (1807142241215000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G027082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G027082F02LogValue.lo = N3.frac (1078074215677) (549755813888) := by simp only [q11EdgeS005G027082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G027082F02LogValue.hi = N3.frac (539037107839) (274877906944) := by simp only [q11EdgeS005G027082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (1078074215677 : Int) * (1099511627776 : Int) = (1078074215677 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082F02LogValue.lo) = N3.frac (1078074215677) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (539037107839 : Int) * (549755813888 : Int) = (539037107839 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082F02LogValue.hi) = N3.frac (539037107839) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G027082F02AtanValue.lo = N3.frac (726164021973) (549755813888) := by simp only [q11EdgeS005G027082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G027082F02AtanValue.hi = N3.frac (363082010987) (274877906944) := by simp only [q11EdgeS005G027082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((1078074215677 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-21437412099 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082F02LogValue.lo) - (1 : Rat)) = N3.frac (-21437412099) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (13704999256244439445000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (15068806040902192946720612024320000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (35399757252323183807861 : Int) * (-21437412099 : Int) * (15068806040902192946720612024320000 : Int) = (-758879184422616016420840292710239 : Int) * 13704999256244439445000 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G027082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082F02LogValue.lo) - (1 : Rat))) = N3.frac (-758879184422616016420840292710239) (15068806040902192946720612024320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (23545009438909676479250956288 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (1807142241215000000 : Int) * (726164021973 : Int) * (23545009438909676479250956288 : Int) = (20504401221218526972143671875 : Int) * 2740999851248887889 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G027082Y * q11EdgeS005G027082F02AtanValue.lo) = N3.frac (20504401221218526972143671875) (23545009438909676479250956288) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (15068806040902192946720612024320000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (23545009438909676479250956288 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (15068806040902192946720612024320000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-758879184422616016420840292710239 : Int) * 23545009438909676479250956288 + (20504401221218526972143671875 : Int) * 15068806040902192946720612024320000) * (15068806040902192946720612024320000 : Int) = (12363937597157241245751109707289761 : Int) * 15068806040902192946720612024320000 * 23545009438909676479250956288 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G027082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G027082Y * q11EdgeS005G027082F02AtanValue.lo)) = N3.frac (12363937597157241245751109707289761) (15068806040902192946720612024320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((539037107839 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-10718706049 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082F02LogValue.hi) - (1 : Rat)) = N3.frac (-10718706049) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (13704999256244439445000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (7534403020451096473360306012160000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (35399757252323183807861 : Int) * (-10718706049 : Int) * (7534403020451096473360306012160000 : Int) = (-379439592193608129584258554451189 : Int) * 13704999256244439445000 * 549755813888 := by decide +kernel
  have hBridge67 : (q11EdgeS005G027082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082F02LogValue.hi) - (1 : Rat))) = N3.frac (-379439592193608129584258554451189) (7534403020451096473360306012160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (11772504719454838239625478144 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (1807142241215000000 : Int) * (363082010987 : Int) * (11772504719454838239625478144 : Int) = (10252200610623381784831328125 : Int) * 2740999851248887889 * 274877906944 := by decide +kernel
  have hBridge72 : (q11EdgeS005G027082Y * q11EdgeS005G027082F02AtanValue.hi) = N3.frac (10252200610623381784831328125) (11772504719454838239625478144) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (7534403020451096473360306012160000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (11772504719454838239625478144 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (7534403020451096473360306012160000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-379439592193608129584258554451189 : Int) * 11772504719454838239625478144 + (10252200610623381784831328125 : Int) * 7534403020451096473360306012160000) * (7534403020451096473360306012160000 : Int) = (6181968798605356212707791445548811 : Int) * 7534403020451096473360306012160000 * 11772504719454838239625478144 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G027082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G027082Y * q11EdgeS005G027082F02AtanValue.hi)) = N3.frac (6181968798605356212707791445548811) (7534403020451096473360306012160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (15068806040902192946720612024320000 : Nat) := by decide +kernel
  have hInt79 : (902147994756 : Int) * 15068806040902192946720612024320000 ≤ (12363937597157241245751109707289761 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (12363937597157241245751109707289761 : Int) * 1099511627776 < ((902147994756 : Int)+1) * 15068806040902192946720612024320000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G027082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G027082Y * q11EdgeS005G027082F02AtanValue.lo))) = N3.frac (902147994756) 1099511627776 := root129_rdn_cert (902147994756 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (7534403020451096473360306012160000 : Nat) := by decide +kernel
  have hInt83 : ((902147994761 : Int)-1) * 7534403020451096473360306012160000 < (6181968798605356212707791445548811 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (6181968798605356212707791445548811 : Int) * 1099511627776 ≤ (902147994761 : Int) * 7534403020451096473360306012160000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G027082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G027082Y * q11EdgeS005G027082F02AtanValue.hi))) = N3.frac (902147994761) 1099511627776 := root129_rup_cert (902147994761 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G027082F02.g.lo = N3.frac (225536998689) (274877906944) := by simp only [q11EdgeS005G027082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (902147994756 : Int) * 274877906944 = (225536998689 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G027082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G027082Y * q11EdgeS005G027082F02AtanValue.lo))) = q11EdgeS005G027082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G027082F02.g.hi = N3.frac (902147994761) (1099511627776) := by simp only [q11EdgeS005G027082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (902147994761 : Int) * 1099511627776 = (902147994761 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G027082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G027082Y * q11EdgeS005G027082F02AtanValue.hi))) = q11EdgeS005G027082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G027082F02.l.lo = N3.frac (1078074215677) (1099511627776) := by simp only [q11EdgeS005G027082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1078074215677 : Int) * 1099511627776 = (1078074215677 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082F02LogValue.lo) = q11EdgeS005G027082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G027082F02.l.hi = N3.frac (539037107839) (549755813888) := by simp only [q11EdgeS005G027082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (539037107839 : Int) * 549755813888 = (539037107839 : Int) * 549755813888 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082F02LogValue.hi) = q11EdgeS005G027082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G027082F02.a.lo = N3.frac (726164021973) (549755813888) := by simp only [q11EdgeS005G027082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (726164021973 : Int) * 549755813888 = (726164021973 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G027082F02AtanValue.lo = q11EdgeS005G027082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G027082F02.a.hi = N3.frac (363082010987) (274877906944) := by simp only [q11EdgeS005G027082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (363082010987 : Int) * 274877906944 = (363082010987 : Int) * 274877906944 := by decide +kernel
  have hBridge115 : q11EdgeS005G027082F02AtanValue.hi = q11EdgeS005G027082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G027082F02_exact : edge (q11EdgeS005G027082X + frequencyEdge 2) q11EdgeS005G027082Y = q11EdgeS005G027082F02 := by
  rw [q11EdgeS005G027082F02U_exact]
  exact q11EdgeS005G027082F02AtU_exact

end Li2Lean.P0.Q11Data
end
